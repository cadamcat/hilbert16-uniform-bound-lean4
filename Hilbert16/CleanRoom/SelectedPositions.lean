import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalOpening
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The structural positions before the final correction

The two final steps keep the earlier stages and the instruction
immediately before each solve. Since neither step changes coordinates,
the structural indices and offsets are unchanged as well.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  {V : Segment X I E} {S : Segment E E Z}

theorem Endpoint.Earlier.instruction_at (h : E.Earlier Z) {i : ℕ} {instr : Instruction}
    (mem : E.instructions[i]? = some instr) :
    Z.instructions[i]? = some instr ∧ Z.atStep i = E.atStep i := by
  have lt : i < E.path.length := by
    simpa only [instructions, List.length_map] using (List.getElem?_eq_some_iff.mp mem).choose
  rw [← h.instructions_eq, List.getElem?_take_of_lt lt] at mem
  exact ⟨mem, h.atStep_lt lt⟩

namespace Segment

theorem selected_shape (V : Segment X I E) (steps : S.changes = [.select, .adjust]) :
    (V.extend S).shape = V.shape := by
  unfold shape
  rw [extend_changes, steps, Change.cast_select_adjust, List.filterMap_append]
  simp [Change.shape]

theorem selected_position {j : ℕ} (hj : j < V.changes.length) (S : Segment E E Z) :
    j < (V.extend S).changes.length ∧ (V.extend S).structuralIndex j = V.structuralIndex j ∧
    (V.extend S).stage j = V.stage j ∧ (V.extend S).stage (j + 1) = V.stage (j + 1) ∧
    (V.extend S).changes[j]? = V.changes[j]? := by
  refine ⟨?_, ?_, V.extend_stage S hj.le, V.extend_stage S hj, V.extend_getElem? S hj⟩
  · rw [extend_changes, List.length_append]
    omega
  · unfold structuralIndex
    rw [extend_changes, List.take_append_of_le_length hj.le]

theorem selected_instruction (S : Segment E E Z) {j : ℕ} (hj : j < V.changes.length)
    {instr : Instruction} (mem : E.instructions[V.boundary (j + 1) - 1]? = some instr) :
    Z.instructions[(V.extend S).boundary (j + 1) - 1]? = some instr ∧
    Z.atStep ((V.extend S).boundary (j + 1) - 1) = E.atStep (V.boundary (j + 1) - 1) := by
  rw [V.extend_boundary S hj]
  exact S.earlier.instruction_at mem

end Segment

#print axioms Endpoint.Earlier.instruction_at
#print axioms Segment.selected_shape
#print axioms Segment.selected_position
#print axioms Segment.selected_instruction

end Hilbert16.CleanRoom
