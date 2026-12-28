import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
/-! # The calculation which keeps the law of the list

The operations of the calculus act on the members of one list on one chart (`04-calculus.tex:223–241,407–432`). The
record of the operations (`Calculation.Done`) keeps the joint law of the list of the operands with the output, on the
room of the output. The second calculation keeps the law of that list as well (`ListedLaw`, over a served chart of the
frame with one ceiling of the angles): its record (`Calculation.ListedDone`) is the record of the calculation together
with the operands and the output selected, on the room of the output, from a list which has the law of a list
(`JointGrowth.ListedBy`). So every output of the second calculation is an output of the calculation
(`Calculation.ListedDone.done`), and its run (`Calculation.listedRun`) returns a field on a chosen output.

The rules of the selected lists: a list with the law of a list passes to the recut of all its members to the rooms of an
appended member, which exposes the old selection followed by the new member (`JointGrowth.listedBy_of_append_selected`),
to an ordinary coordinate of the frame (`JointGrowth.ListedBy.coordinate`) and to every selection of its members
(`JointGrowth.ListedBy.select`). The rules of the outputs, which read the joint law of the list, are in
`Hilbert16.CleanRoom.Calculus.ListedCalculationRules`.
Source: `04-calculus.tex:185–241,245–354,407–432,561–586,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

namespace JointGrowth

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The visible cores select members of one list which has the law of a list. Every retained member is defined on the
contextual room, including members outside the selection. Source: `04-calculus.tex:223–241,407–432`. -/
def ListedBy (C : PacketCore Tag F n b) (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw C Y

/-- A list with the law of a list selects all its members. -/
theorem ListedBy.of_law {Y : Fin s → FrameAtom C} (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain)
    (law : ListedLaw C Y) : ListedBy C (fun e => (Y e).core) :=
  ⟨s, Y, id, fun _ => rfl, room, law⟩

/-- Every selection of the visible members is a selection from the same list. -/
theorem ListedBy.select {X : Fin s → PacketCore Tag F n b} (h : ListedBy C X) (index : Fin t → Fin s) :
    ListedBy C (X ∘ index) := by
  obtain ⟨u, Y, old, same, room, law⟩ := h
  exact ⟨u, Y, old ∘ index, fun e => same (index e), room, law⟩

/-- The selected members of a list of a field pass to the list with an ordinary coordinate of the field appended; the
coordinate is visible after the old members. -/
theorem ListedBy.coordinate (P : RealPacketField Tag F n b) {X : Fin s → PacketCore Tag F n b}
    (h : ListedBy P.core X) (j : Fin n) :
    ListedBy P.core (Fin.snoc X (coordinateAtom P j).core : Fin (s + 1) → PacketCore Tag F n b) := by
  obtain ⟨t, Y, index, same, room, law⟩ := h
  refine ⟨t + 1, Fin.snoc (α := fun _ => FrameAtom P.core) Y (coordinateAtom P j),
    Fin.snoc (fun e => (index e).castSucc) (Fin.last t), ?_, ?_, law.coordinate P j⟩
  · intro e
    induction e using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast e => simp only [Fin.snoc_castSucc]; exact same e
  · intro e
    induction e using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact fun _ hx => hx
    | cast e => simp only [Fin.snoc_castSucc]; exact room e

/-- Append a member to the entire list with the law of a list, recut all members to the rooms of the new member, and
expose the old selection followed by the new member. Source: `04-calculus.tex:223–241,623–652`. -/
theorem listedBy_of_append_selected {X : Fin (s + 1) → PacketCore Tag F n b} {Z₀ : Fin t → FrameAtom (X 0)}
    (out : FrameAtom (X 0)) (index : Fin (s + 1) → Fin t) (same : ∀ i, (Z₀ (index i)).core = X i)
    (rooms : ∀ i, (X 0).realDomain ⊆ (Z₀ i).core.realDomain)
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness
      (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    (law : ListedLaw (X 0) (Fin.snoc Z₀ out)) :
    ListedBy (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) := by
  let Z : Fin (t + 1) → FrameAtom (X 0) := Fin.snoc Z₀ out
  let U := out.core.ordinaryDomain
  let V := out.core.freeDomain
  have above (e : Fin t) : (Z e.castSucc).core = (Z₀ e).core :=
    congrArg FrameAtom.core (Fin.snoc_castSucc (α := fun _ => FrameAtom (X 0)) out Z₀ e)
  have last : (Z (Fin.last t)).core = out.core :=
    congrArg FrameAtom.core (Fin.snoc_last (α := fun _ => FrameAtom (X 0)) out Z₀)
  have own : Inside out.core U V :=
    ⟨out.core.ordinaryDomain_open, out.core.ordinary_contains, out.core.freeDomain_open,
      fun x hx => (out.core.real_domain_product x).mpr hx⟩
  have cut (i : Fin (t + 1)) : Inside (Z i).core U V := by
    induction i using Fin.lastCases with
    | last => exact last.symm ▸ own
    | cast e =>
      exact (above e).symm ▸ ⟨own.1, own.2.1, own.2.2.1, (inside 0).2.2.2.trans (rooms e)⟩
  have recutLaw := law.recut (inside 0) cut ⟨_, (regime.admissible 0).2⟩ ⟨regime⟩
  let visible : Fin (s + 1 + 1) → Fin (t + 1) :=
    Fin.snoc (fun e => (index e).castSucc) (Fin.last t)
  refine ⟨t + 1, _, visible, ?_, fun _ => Subset.rfl, recutLaw⟩
  intro i
  show recut (Z (visible i)).core U V (cut (visible i)) = _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last (α := fun _ => PacketCore Tag F n b)]
    have hv : visible (Fin.last (s + 1)) = Fin.last t := Fin.snoc_last _ _
    generalize visible (Fin.last (s + 1)) = a at hv ⊢
    subst hv
    exact (recut_congr last (cut _)).trans (recut_self _ _)
  | cast e =>
    rw [Fin.snoc_castSucc (α := fun _ => PacketCore Tag F n b)]
    have hv : visible e.castSucc = (index e).castSucc := Fin.snoc_castSucc _ _ _
    generalize visible e.castSucc = a at hv ⊢
    subst hv
    exact recut_congr ((above (index e)).trans (same e)) (cut _)

end JointGrowth

namespace Calculation

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

variable (X : Fin (s + 1) → PacketCore Tag F n b) (A : PacketRegimeWitness (X 0))
    (v : Space (n + k) → ℝ) (spec : PacketCore Tag F n b → Prop)

/-- The record of the second calculation: the record of the calculation (`Done`), and the operands and the output
selected, on the room of the output, from a list which has the law of a list.
Source: `04-calculus.tex:185–241,407–432,561–586,623–652`. -/
def ListedDone (K : PacketCore Tag F n b) : Prop :=
  Done X A v spec K ∧
  ∃ h : ∀ i, Inside (X i) K.ordinaryDomain K.freeDomain,
    JointGrowth.ListedBy (recut (X 0) K.ordinaryDomain K.freeDomain (h 0))
      (Fin.snoc (fun i => recut (X i) K.ordinaryDomain K.freeDomain (h i)) K :
        Fin (s + 1 + 1) → PacketCore Tag F n b)

variable {X A v spec} in
/-- An output of the second calculation is an output of the calculation. -/
theorem ListedDone.done {K : PacketCore Tag F n b} (h : ListedDone X A v spec K) : Done X A v spec K :=
  h.1

open Classical in
/-- The run of the second calculation: the field on a chosen output. -/
def listedRun : Option (RealPacketField Tag F n b) :=
  if ready : ∃ K, ListedDone X A v spec K then
    some ready.choose_spec.done.field
  else none

variable {X A v spec} in
theorem listedRun_spec {R : RealPacketField Tag F n b} (ok : listedRun X A v spec = some R) :
    ListedDone X A v spec R.core ∧ EqOn R.value v R.core.realDomain := by
  classical
  unfold listedRun at ok
  split at ok <;> [skip; contradiction]
  rename_i h
  cases Option.some.inj ok
  exact ⟨h.choose_spec, h.choose_spec.done.field_value⟩

variable {X A v spec} in
/-- An output of the second calculation makes its run succeed. -/
theorem listedRun_isSome {K : PacketCore Tag F n b} (h : ListedDone X A v spec K) :
    (listedRun X A v spec).isSome := by
  have found : ∃ K, ListedDone X A v spec K := ⟨K, h⟩
  rw [listedRun, dite_eq_left found]
  rfl

end Calculation

#print axioms JointGrowth.ListedBy.of_law
#print axioms JointGrowth.ListedBy.select
#print axioms JointGrowth.ListedBy.coordinate
#print axioms JointGrowth.listedBy_of_append_selected
#print axioms Calculation.ListedDone.done
#print axioms Calculation.listedRun_spec
#print axioms Calculation.listedRun_isSome

end Hilbert16.CleanRoom
