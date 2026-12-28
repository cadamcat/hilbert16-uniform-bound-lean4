import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularJoinOnlySourceFloor
import Hilbert16.CleanRoom.Calculus.AngularMeasuredDerivativeTerms
import Hilbert16.CleanRoom.Calculus.AngularRetainedSourceFloor
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedProductTerm
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.SymbolSourceOrigins
import Hilbert16.OwningSymbols.Tails
/-! # Measured floors on the selected tail sources

The rate lower bound uses the precision and geometric comparison of each
specific term in the differentiated source decomposition.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : PacketAtlas Tag F n b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, TailEvalOn R V (E i)} {B : DifferentiatedPacketBounds A E}

/-- The measured source bound on all requested occurrences, with its
common reserve. -/
def TailSourceFloor (X : TailLabelBoundsOn R V A E B L) (reserve rate : ℝ) : Prop :=
  ∀ i sign j α ha word hw direction q,
    let src := (X.sources i sign j α ha word hw direction).source q
    rate ≤ reserve * (src.precision * src.costLower)

/-- The selected source list carries a physical rate depending on the exact
raw atom. Other labels may have smaller rates in the same response. -/
def TailSourceFloorsByLabel (X : TailLabelBoundsOn R V A E B L) (reserve : ℝ)
    (rate : Bool → (j : Fin m) → Space j.val → ℝ) : Prop :=
  ∀ i sign j α ha word hw direction q,
    let src := (X.sources i sign j α ha word hw direction).source q
    rate sign j α ≤ reserve * (src.precision * src.costLower)

/-- Enlarging the reserve increases the rate available at each label. -/
theorem TailSourceFloorsByLabel.raise {X : TailLabelBoundsOn R V A E B L} {r r' : ℝ}
    {rate : Bool → (j : Fin m) → Space j.val → ℝ}
    (paid : TailSourceFloorsByLabel X r rate) (h : r ≤ r') : TailSourceFloorsByLabel X r' rate := by
  intro i sign j α ha word hw direction q
  let s := (X.sources i sign j α ha word hw direction).source q
  exact (paid i sign j α ha word hw direction q).trans
    (mul_le_mul_of_nonneg_right h (mul_pos s.precision_positive s.costLower_positive).le)

/-- Enlarge a tail reserve without changing its source selection. -/
theorem TailSourceFloor.raise {X : TailLabelBoundsOn R V A E B L} {r r' rate : ℝ}
    (paid : TailSourceFloor X r rate) (h : r ≤ r') : TailSourceFloor X r' rate := by
  intro i sign j α ha word hw direction q
  let s := (X.sources i sign j α ha word hw direction).source q
  exact (paid i sign j α ha word hw direction q).trans
    (mul_le_mul_of_nonneg_right h (mul_pos s.precision_positive s.costLower_positive).le)

/-- Enlarge the reserve of the original join comparison. -/
theorem selectedJoinReserve_raise {X : TailLabelBoundsOn R V A E B L} {r r' : ℝ}
    (paid : SelectedJoinReserve X r) (h : r ≤ r') : SelectedJoinReserve X r' := by
  intro i sign j α ha word hw direction q p join
  obtain ⟨parent, used, member, fromSign, band, active, pay⟩ :=
    paid i sign j α ha word hw direction q p join
  let s := (X.sources i sign j α ha word hw direction).source q
  exact ⟨parent, used, member, fromSign, band, active, pay.trans
    (mul_le_mul_of_nonneg_right h (mul_pos s.precision_positive s.costLower_positive).le)⟩

/-- A direct copy of the input sources carries their original floor. -/
theorem tailSourceFloor_of_copy {X : TailLabelBoundsOn R V A E B L} {rate : ℝ}
    (copy : TailSourceFactorOutput B X 1) (paid : HasReservedSourceFloor B rate) :
    TailSourceFloor X B.joinReserve rate := by
  intro i sign j α ha w hw direction q
  let s := (X.sources i sign j α ha w hw direction).source q
  obtain ⟨parent, _, _, _, _, _, prec, cost, _⟩ := copy.sources_retained i sign j α ha w hw direction q
  have p : parent.term.precision ≤ s.precision := by simpa only [one_mul] using prec
  have l : parent.term.costLower ≤ s.costLower := by simpa only [one_mul] using cost
  exact (paid parent).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul p l parent.term.costLower_positive.le s.precision_positive.le) B.joinReserve_positive.le)

/-- The actual retained symbol terms keep the common reserved floor.
Their cost is copied and their precision uses the same reserve as the
loss calculation, whose square exceeds the old reserve. -/
theorem TailLabelBoundsRetainedOrigins.sourceFloor {X : TailLabelBoundsOn R V A E B L} {rate : ℝ}
    (origins : TailLabelBoundsRetainedOrigins B X) (paid : HasReservedSourceFloor B rate) :
    TailSourceFloor X ((1 + B.joinReserve) / 2) rate := by
  obtain ⟨r, _, rEq, terms⟩ := origins
  rw [← rEq]
  intro i sign j α ha word hw direction q
  obtain ⟨parent, _, _, _, _, _, product⟩ := retainedOrigin_product (terms i sign j α ha word hw direction q)
  dsimp only
  rw [product, ← mul_assoc]
  have reserve : B.joinReserve ≤ r * r := by
    rw [rEq]
    nlinarith [sq_nonneg ((1 - B.joinReserve) / 2)]
  exact (paid parent).trans (mul_le_mul_of_nonneg_right reserve
    (mul_pos parent.term.precision_positive parent.term.costLower_positive).le)

#print axioms TailSourceFloor.raise
#print axioms tailSourceFloor_of_copy
#print axioms TailLabelBoundsRetainedOrigins.sourceFloor

end Hilbert16.CleanRoom
