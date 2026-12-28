import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.MatchesStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixExtension
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
/-! # The boundaries of a single appended change

The last position in the new segment reads the history
immediately before the last instruction. These boundaries
are unchanged in every further extension.
Source: `05-elimination.tex:254–269,310–332,408–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z W : Endpoint source}
  {V : Segment X I E} {S : Segment E E Z}

def oneChange (step : E.Earlier Z) (c : Change E.m E.k)
    (expanded : Z.instructions = E.instructions ++ c.instructions) : Segment E E Z where
  retention := Retention.identity E
  clock := id
  initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
  earlier := step
  sameFlag := step.current.choose.symm
  sameFree := (Endpoint.inputAt_free step).choose
  changes := [c]
  expands := by simpa using expanded.symm

theorem boundary_end (V : Segment X I E) : V.boundary V.changes.length = E.path.length := by
  have eq := congrArg List.length V.expands
  rw [List.length_append] at eq
  rw [boundary, List.take_length, eq, Endpoint.instructions, List.length_map]

theorem next_change (V : Segment X I E) {c : Change E.m E.k} (one : S.changes = [c]) :
    let j := V.changes.length
    let B := V.extend S
    B.changes.take j = V.changes ∧ B.changes.length = j + 1 ∧
    B.changes[j]? = some (Change.cast V.sameFlag.symm V.sameFree.symm c) ∧
    B.structuralIndex j = V.shape.length ∧ B.stage j = E ∧ B.stage (j + 1) = Z ∧
    B.boundary j = E.path.length ∧ B.boundary (j + 1) = Z.path.length := by
  intro j B
  have changes : B.changes = V.changes ++ [Change.cast V.sameFlag.symm V.sameFree.symm c] := by
    rw [Segment.extend_changes, one, List.map_singleton]
  have sub : B.changes.take j = V.changes := by rw [changes, List.take_left]
  have length : B.changes.length = j + 1 := by rw [changes, List.length_append, List.length_singleton]
  refine ⟨sub, length, ?_, (V.structuralIndex_prefix sub le_rfl).1.trans V.structuralIndex_last,
    (V.extend_stage S le_rfl).trans V.stage_last, ?_,
    (V.extend_boundary S le_rfl).trans V.boundary_end, ?_⟩
  · rw [changes, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [← length, B.stage_last]
  · rw [← length, B.boundary_end]

theorem last_instruction {i : Instruction} (step : W.Earlier Z)
    (read : Z.instructions = W.instructions ++ [i]) :
    Z.instructions[Z.path.length - 1]? = some i ∧ Z.atStep (Z.path.length - 1) = W := by
  rw [Endpoint.one_step_length read, Nat.add_sub_cancel]
  refine ⟨?_, step.atStep_length⟩
  rw [read, ← show W.instructions.length = W.path.length from List.length_map _,
    List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

#print axioms oneChange
#print axioms boundary_end
#print axioms next_change
#print axioms last_instruction

end Hilbert16.CleanRoom.Segment
