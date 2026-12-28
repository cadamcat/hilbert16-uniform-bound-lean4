import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.BlockSelections
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.Retest.PrefixSupport
/-! # Corrections after selections along a calculation

Every correction of a list of operations follows a selection when this holds
for each of two consecutive parts of the list: a part has no correction at its
first operation. A list without corrections has the property, and only a
correction change contributes a correction. So it passes to the concatenation
of two calculations and holds for calculations of selections and cuts.
Source: `05-elimination.tex:41–48,383–401,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Instruction.SelectsBeforeCorrections

theorem nil : Instruction.SelectsBeforeCorrections [] := by
  intro j hj
  simp at hj

/-- A list without corrections. -/
theorem of_no_adjust {xs : List Instruction} (h : ∀ q ∈ xs, q ≠ .adjust) :
    Instruction.SelectsBeforeCorrections xs := by
  intro j hj
  exact absurd rfl (h _ (List.mem_of_getElem? hj))

/-- Two consecutive parts with the property. -/
theorem append {xs ys : List Instruction} (hx : Instruction.SelectsBeforeCorrections xs)
    (hy : Instruction.SelectsBeforeCorrections ys) :
    Instruction.SelectsBeforeCorrections (xs ++ ys) := by
  intro j hj
  rcases Nat.lt_or_ge j xs.length with lt | ge
  · rw [List.getElem?_append_left lt] at hj
    obtain ⟨j',rfl,sel⟩ := hx j hj
    exact ⟨j',rfl,by rw [List.getElem?_append_left (by omega)]; exact sel⟩
  · rw [List.getElem?_append_right ge] at hj
    obtain ⟨j',eq,sel⟩ := hy _ hj
    refine ⟨xs.length + j',by omega,?_⟩
    rw [List.getElem?_append_right (by omega),show xs.length + j' - xs.length = j' by omega]
    exact sel

end Instruction.SelectsBeforeCorrections

/-- Lists paired position by position by a relation which matches corrections
with corrections and selections with selections. -/
theorem Instruction.SelectsBeforeCorrections.of_forall₂ {R : Instruction → Instruction → Prop}
    (kinds : ∀ i j, R i j → (i = .adjust ↔ j = .adjust) ∧ (i = .select ↔ j = .select))
    {is js : List Instruction} (pairs : List.Forall₂ R is js) (h : Instruction.SelectsBeforeCorrections is) :
    Instruction.SelectsBeforeCorrections js := by
  have read : ∀ (t : ℕ) (i : Instruction), i = .adjust ∨ i = .select → (is[t]? = some i ↔ js[t]? = some i) := by
    intro t i hi
    rcases Nat.lt_or_ge t is.length with lt | ge
    · have lt' : t < js.length := pairs.length_eq ▸ lt
      have pair := (List.forall₂_iff_get.mp pairs).2 t lt lt'
      rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt',Option.some.injEq,Option.some.injEq]
      rcases hi with rfl | rfl
      · exact (kinds _ _ pair).1
      · exact (kinds _ _ pair).2
    · have ge' : js.length ≤ t := pairs.length_eq ▸ ge
      rw [List.getElem?_eq_none ge,List.getElem?_eq_none ge']
  intro j hj
  obtain ⟨j',eq,sel⟩ := h j ((read j _ (Or.inl rfl)).mpr hj)
  exact ⟨j',eq,(read j' _ (Or.inr rfl)).mp sel⟩

/-- A replayed operation is a correction or a selection exactly when the
old one is. -/
theorem LiftedInstruction.kinds {e M K : ℕ} {i j : Instruction} (h : LiftedInstruction source e M K i j) :
    (i = .adjust ↔ j = .adjust) ∧ (i = .select ↔ j = .select) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,step,_,_,_⟩ := h
  exact Retention.step_kinds step

/-- The operations of a replayed list of changes are paired one for one with
the old operations. -/
theorem LiftedRetestedChange.forall₂_instructions {e M K M' K' : ℕ} {cs : List (Change M K)}
    {ds : List (Change M' K')} (pairs : List.Forall₂ (LiftedRetestedChange source e) cs ds) :
    List.Forall₂ (LiftedInstruction source e M' K') (cs.flatMap Change.instructions)
      (ds.flatMap Change.instructions) := by
  induction pairs with
  | nil => exact .nil
  | cons head _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact List.rel_append head.1 ih

/-- The replay of a list of changes, one change for each change, has its
corrections after selections when the old list has. -/
theorem LiftedRetestedChange.selectsBeforeCorrections {e M K M' K' : ℕ} {cs : List (Change M K)}
    {ds : List (Change M' K')} (pairs : List.Forall₂ (LiftedRetestedChange source e) cs ds)
    (h : Instruction.SelectsBeforeCorrections (cs.flatMap Change.instructions)) :
    Instruction.SelectsBeforeCorrections (ds.flatMap Change.instructions) :=
  Instruction.SelectsBeforeCorrections.of_forall₂ (fun _ _ r => r.kinds)
    (LiftedRetestedChange.forall₂_instructions pairs) h

/-- Only a correction change has a correction among its operations. -/
theorem Change.eq_adjust_of_mem {m' k' : ℕ} (c : Change m' k') (h : Instruction.adjust ∈ c.instructions) :
    c = .adjust := by
  cases c
  case adjust => rfl
  all_goals simp [Change.instructions,Replacement.regular,Replacement.system,Replacement.thickness,
    Replacement.withFresh,Replacement.promotion] at h

/-- A list of changes without a correction change has no correction. -/
theorem Change.selectsBeforeCorrections_of_no_adjust {m' k' : ℕ} (cs : List (Change m' k'))
    (h : ∀ c ∈ cs, c ≠ .adjust) : Instruction.SelectsBeforeCorrections (cs.flatMap Change.instructions) := by
  apply Instruction.SelectsBeforeCorrections.of_no_adjust
  intro q hq eq
  subst eq
  obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp hq
  exact h c hc (c.eq_adjust_of_mem hq)

namespace Segment

variable {X I E E' : Endpoint source}

/-- Every correction of the calculation follows a selection. -/
def PairedCorrections (C : Segment X I E) : Prop :=
  Instruction.SelectsBeforeCorrections (C.changes.flatMap Change.instructions)

/-- The continuation of the start by the calculation. -/
theorem PairedCorrections.drop {C : Segment X I E} (h : C.PairedCorrections) :
    Instruction.SelectsBeforeCorrections (E.instructions.drop I.path.length) := by
  rw [← C.expands,show I.path.length = I.instructions.length from (List.length_map _).symm,List.drop_left]
  exact h

/-- Two consecutive calculations with the property. -/
theorem PairedCorrections.extend {C : Segment X I E} {S : Segment E E E'} (hC : C.PairedCorrections)
    (hS : S.PairedCorrections) : (C.extend S).PairedCorrections := by
  unfold PairedCorrections
  rw [Segment.extend_changes,List.flatMap_append,Change.flatMap_cast]
  exact hC.append hS

/-- A calculation without correction changes. -/
theorem PairedCorrections.of_no_adjust {C : Segment X I E} (h : ∀ c ∈ C.changes, c ≠ .adjust) :
    C.PairedCorrections :=
  Change.selectsBeforeCorrections_of_no_adjust _ h

end Segment

#print axioms Instruction.SelectsBeforeCorrections.append
#print axioms Instruction.SelectsBeforeCorrections.of_forall₂
#print axioms LiftedRetestedChange.selectsBeforeCorrections
#print axioms Change.eq_adjust_of_mem
#print axioms Change.selectsBeforeCorrections_of_no_adjust
#print axioms Segment.PairedCorrections.drop
#print axioms Segment.PairedCorrections.extend

end Hilbert16.CleanRoom
