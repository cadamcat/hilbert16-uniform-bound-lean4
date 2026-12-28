import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Zero-child transition identities of ordinary function leaves -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A path evaluation supplies an ambient representative at its point. -/
theorem sample {s : ℕ} {g : LiftedFunction Tag s} {domain : Set ℂ}
    {input : ℂ → ComplexSpace s} (Ev : LiftedEvaluation g domain input) {z : ℂ}
    (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g Ev.lift (input z),
      ∀ word, Ev.jet word z =
        complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, _, hW, hlift, hrep⟩ := Ev.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hW, hz⟩).1, hlift⟩, (hrep z ⟨hW, hz⟩).2⟩

/-- Every independent derivative of the zero ambient function vanishes. -/
theorem jet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons _ rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- The constant tree has the single child `0` at every prefix. -/
theorem core_children (P : RealPacketField Tag F n b) (I : Input n b)
    (sign : Bool) (band : Fin m) (α : Space band.val) :
    (I.core P).tree.children sign band α = ({0} : Set ℝ) := by
  dsimp [Input.core, Input.atlas, Input.tree]

/-- Every representative of a ordinary function raw carries the ordinary function value. -/
theorem core_raw_value (P : RealPacketField Tag F n b) (I : Input n b)
    (sign : Bool) (α : PacketLabel m)
    (r : ((I.core P).raw sign α).Representative) (x : ComplexSpace (n + k)) :
    ((I.core P).raw sign α).value r x = I.rawValue k α x := by
  dsimp [Input.core, Input.atlas, Input.raw]

/-- Extending a prefix by the child `0` yields the zero prefix exactly when
the original prefix is zero. -/
theorem zero_child_prefix (band : Fin m) (α : Space band.val) :
    (PacketLabel.child band α (0 : ℝ)).2 = 0 ↔ α = 0 := by
  change (Fin.snoc α (0 : ℝ) : Space (band.val + 1)) = 0 ↔ α = 0
  constructor
  · intro h
    funext i
    have hi := congrFun h i.castSucc
    rw [Fin.snoc_castSucc] at hi
    exact hi.trans (Pi.zero_apply (M := fun _ => ℝ) i.castSucc)
  · intro hα
    subst hα
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.snoc_last]
      exact (Pi.zero_apply (M := fun _ => ℝ) (Fin.last band.val)).symm
    · rw [Fin.snoc_castSucc]
      exact (Pi.zero_apply (M := fun _ => ℝ) j').trans
        (Pi.zero_apply (M := fun _ => ℝ) j'.castSucc).symm

/-- The ordinary function raw at a prefix equals the ordinary function raw at its zero child:
both are the ordinary function on the zero prefix and zero elsewhere. -/
theorem rawValue_zero_child (I : Input n b) (band : Fin m) (α : Space band.val)
    (x : ComplexSpace (n + k)) :
    I.rawValue k (⟨band.castSucc, α⟩ : PacketLabel m) x =
      I.rawValue k (PacketLabel.child band α 0) x := by
  have hprefix := zero_child_prefix band α
  by_cases hα : α = 0
  · have hc : (PacketLabel.child band α 0).2 = 0 := hprefix.mpr hα
    simp [Input.rawValue, hα, hc]
  · have hc : (PacketLabel.child band α 0).2 ≠ 0 := fun h => hα (hprefix.mp h)
    simp [Input.rawValue, hα, hc]

/-- At the single child `0`, the transition formula's atoms are the parent raw,
the current logarithm, and the zero child. -/
theorem transition_atoms (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (α : Space band.val) :
    (PacketFormula.transition (C := C) sign band α [0]).atoms =
      ([.raw sign ⟨band.castSucc, α⟩, .logarithm sign band band,
        .raw sign (PacketLabel.child band α 0)] : List (PacketAtom C)) := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.sum,
    PacketFormula.atoms, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    List.append_nil, List.nil_append, List.cons_append]

/-- The transition remainder at the child `0` is identically zero when the two
raw atoms carry the ordinary function values. The extracted factor is `exp(0) = 1`,
and the zero child agrees with its parent. -/
theorem transition_value_zero {C : PacketCore Tag F n b} (I : Input n b)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (band : Fin m) (α : Space band.val)
    (hparent : v (.raw sign ⟨band.castSucc, α⟩) =
      I.rawValue k ⟨band.castSucc, α⟩)
    (hchild : v (.raw sign (PacketLabel.child band α 0)) =
      I.rawValue k (PacketLabel.child band α 0))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign band α [0]).eval v x = 0 := by
  have hcoord := rawValue_zero_child I band α x
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.sum,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, PacketFormula.eval,
    hparent, hchild]
  have hexp : Complex.exp ((-((0 : ℝ) : ℂ)) *
      Complex.exp (v (.logarithm sign band band) x)) = 1 := by
    rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  rw [hexp, hcoord]
  ring

/-- Every divisor in the zero-child transition is trivially regular. -/
theorem transition_regular {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (band : Fin m) (α : Space band.val) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign band α [0]).RegularAt v x := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.sum,
    PacketFormula.RegularAt, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  repeat constructor

/-- The source truncation of the constant tree retains exactly the child `0`. -/
theorem source_terms (P : RealPacketField Tag F n b) (I : Input n b)
    (t : TransitionRequest m) :
    (sourcePrefixTruncation (I.core P).tree t.sign t.band t.prefixValues
      t.budget).terms = {0} := by
  set Q := sourcePrefixTruncation (I.core P).tree t.sign t.band t.prefixValues
    t.budget
  ext a
  constructor
  · intro ha
    have h := (Q.exact_terms a).mp ha
    rw [core_children] at h
    exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp h.1)
  · intro ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst ha0
    refine (Q.exact_terms 0).mpr ⟨?_, ?_⟩
    · rw [core_children]
      exact Set.mem_singleton 0
    · change (0 : ℝ) < max 0 t.budget + 1
      have hmax := le_max_left (0 : ℝ) t.budget
      linarith

/-- The parent band and the zero-child fringe of a requested transition. -/
def parentUse (t : TransitionRequest m) : PacketDomainUse m :=
  { sign := t.sign
    label := ⟨t.band.castSucc, t.prefixValues⟩
    backgroundNode := none
    owner := t.band
    region := .band }

def childUse (t : TransitionRequest m) : PacketDomainUse m :=
  { sign := t.sign
    label := PacketLabel.child t.band t.prefixValues 0
    backgroundNode := none
    owner := t.band
    region := .fringe }

/-- The prepared function request lists the parent and pays the zero child on its fringe. -/
theorem prepare_transition_uses (I : Input n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ (I.prepare R).labels ∧
      childUse t ∈ (I.prepare R).domainUses :=
  coordinateSource_transition ht

end Hilbert16.OrdinaryPacketPackages.FunctionSource
