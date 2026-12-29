import Hilbert16.CleanRoom.Calculus.AngularMeasuredDerivativeTerms
/-! # Measured floors on the selected tail sources

The rate lower bound uses the precision and geometric comparison of each
specific term in the differentiated source decomposition.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–429.
-/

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

end Hilbert16.CleanRoom
