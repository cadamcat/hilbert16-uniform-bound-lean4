import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # Independent positions within a coordinate change

The instructions strictly before the last step of a change are uncut
and do not solve an equation. A solve ends a structural change. These
facts identify the two power bounds that apply at the trial.
Source: `05-elimination.tex:48–58,254–269,319–332,495–506,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

theorem Change.instructions_split (c : Change m k) :
    ∃ (before : List Instruction) (last : Instruction), c.instructions = before ++ [last] ∧
      (∀ i ∈ before, i.noCut ∧ i ≠ .adjust ∧ ¬ i.solves) ∧ (last.solves → c.shape.isSome) := by
  cases c with
  | block d b root fs idx =>
    refine ⟨.passive root :: List.ofFn (fun j => Instruction.absorb (fs j)),
      .solve b root idx, rfl, ?_, fun _ => rfl⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [Instruction.noCut, Instruction.solves]
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      simp [Instruction.noCut, Instruction.solves]
  | regular | scaling | thickness =>
    refine ⟨[_, _, _, _], _, rfl, ?_, fun _ => rfl⟩
    simp [Instruction.noCut, Instruction.solves]
  | promotion =>
    refine ⟨[_, _], _, rfl, ?_, fun _ => rfl⟩
    simp [Instruction.noCut, Instruction.solves]
  | store | narrow | select | adjust | affine | restrict =>
    refine ⟨[], _, rfl, by simp, ?_⟩
    simp [Instruction.solves]

namespace Segment

variable (C : Segment X I E) {j a : ℕ} {c : Change I.m I.k}

theorem boundary_succ (hc : C.changes[j]? = some c) :
    C.boundary (j + 1) = C.boundary j + c.instructions.length := by
  simp only [boundary, List.take_add_one, hc, Option.toList_some, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, Nat.add_assoc]

theorem structuralIndex_succ (hc : C.changes[j]? = some c) (hs : c.shape.isSome) :
    C.structuralIndex (j + 1) = C.structuralIndex j + 1 := by
  obtain ⟨s, he⟩ := Option.isSome_iff_exists.mp hs
  simp [structuralIndex, List.take_add_one, hc, List.filterMap_append, he]

theorem instructions_change (hc : C.changes[j]? = some c) :
    (E.instructions.drop (C.boundary j)).take c.instructions.length = c.instructions := by
  have split := List.take_append_drop (j + 1) C.changes
  rw [List.take_add_one, hc, Option.toList_some] at split
  rw [← C.expands]
  unfold boundary
  rw [← split]
  have take : (((C.changes.take j ++ [c]) ++ C.changes.drop (j + 1)).take j) =
      C.changes.take j := congrArg (List.take j) split
  rw [take, List.flatMap_append, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.append_assoc, ← List.append_assoc I.instructions, ← List.length_append,
    List.drop_left, List.take_left]

theorem instruction_inside (hc : C.changes[j]? = some c)
    (lo : C.boundary j ≤ a) (hi : a < C.boundary (j + 1)) :
    E.instructions[a]? = c.instructions[a - C.boundary j]? := by
  rw [C.boundary_succ hc] at hi
  have e := congrArg (fun l : List Instruction => l[a - C.boundary j]?) (C.instructions_change hc)
  simp only [List.getElem?_take_of_lt (by omega : a - C.boundary j < c.instructions.length),
    List.getElem?_drop, Nat.add_sub_cancel' lo] at e
  exact e

theorem interior_step (hj : j < C.changes.length)
    (lo : C.boundary j ≤ a) (hi : a + 1 < C.boundary (j + 1))
    {i : Instruction} (at_a : E.instructions[a]? = some i) : i.noCut ∧ i ≠ .adjust ∧ ¬ i.solves := by
  have hc := List.getElem?_eq_getElem hj
  obtain ⟨pre, last, split, keep, _⟩ := (C.changes[j]).instructions_split
  rw [C.instruction_inside hc lo (by omega), split] at at_a
  rw [C.boundary_succ hc, split, List.length_append, List.length_singleton] at hi
  rw [List.getElem?_append_left (by omega)] at at_a
  exact keep _ (List.mem_of_getElem? at_a)

theorem solve_boundary (hj : j < C.changes.length)
    (lo : C.boundary j ≤ a) (hi : a < C.boundary (j + 1))
    {i : Instruction} (at_a : E.instructions[a]? = some i) (solve : i.solves) :
    C.boundary (j + 1) = a + 1 ∧ C.structuralIndex (j + 1) = C.structuralIndex j + 1 := by
  have hc := List.getElem?_eq_getElem hj
  have eq : C.boundary (j + 1) = a + 1 := by
    by_contra ne
    exact (C.interior_step hj lo (by omega) at_a).2.2 solve
  obtain ⟨pre, last, split, _, structural⟩ := (C.changes[j]).instructions_split
  rw [C.instruction_inside hc lo hi, split] at at_a
  refine ⟨eq, C.structuralIndex_succ hc (structural ?_)⟩
  rw [C.boundary_succ hc, split, List.length_append, List.length_singleton] at eq
  rw [List.getElem?_append_right (by omega), show a - C.boundary j - pre.length = 0 by omega] at at_a
  obtain rfl := Option.some.inj at_a
  exact solve

/-- At every position inside a change, the suffix from the beginning
of the change has made no cut or correction of the anchors. -/
theorem interior_uncut (hj : j < C.changes.length)
    (lo : C.boundary j ≤ a) (hi : a < C.boundary (j + 1)) :
    ∀ i ∈ (E.atStep a).instructions.drop (C.stage j).instructions.length,
      i.noCut ∧ i ≠ .adjust := by
  have ha := hi.le.trans (C.boundary_le (j + 1))
  have start : (C.stage j).instructions.length = C.boundary j := by
    rw [stage, Endpoint.instructions, List.length_map, E.atStep_path_length (C.boundary_le j)]
  rw [start, E.atStep_instructions ha]
  intro i mem
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_drop] at ht
  have l := (List.getElem?_eq_some_iff.mp ht).choose
  rw [List.length_take] at l
  have pos : C.boundary j + t < a := l.trans_le (min_le_left _ _)
  rw [List.getElem?_take_of_lt pos] at ht
  have h := C.interior_step hj (Nat.le_add_right _ _) (by omega) ht
  exact ⟨h.1, h.2.1⟩

end Segment

#print axioms Segment.interior_uncut
#print axioms Change.instructions_split
#print axioms Segment.instructions_change
#print axioms Segment.interior_step
#print axioms Segment.solve_boundary

end Hilbert16.CleanRoom
