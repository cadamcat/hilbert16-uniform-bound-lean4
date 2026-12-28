import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
/-! # Corrections after the front run keep the added inputs

The corrections after the front run of a start keep the inputs which it adds
(`Retention.LateCorrectionsKeep`) when all its corrections do. The condition
passes to the part of the start before an earlier stage and is read at every
earlier chart of the start.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Corrections which all keep the added inputs keep them after the front run. -/
theorem Retention.CorrectionsKeepAdded.late {E D : Endpoint source} {p : Retention E D}
    (h : p.CorrectionsKeepAdded) : p.LateCorrectionsKeep :=
  fun c hc _ a => h c hc a

/-- A correction late in an earlier chart is late in the later one. -/
theorem Endpoint.LateAt.of_earlier {W I : Endpoint source} (hW : W.Earlier I) {c : ℕ}
    (lt : c < W.path.length) (h : W.LateAt c) : I.LateAt c := by
  obtain ⟨c', hc', i, hi, late⟩ := h
  refine ⟨c', hc', i, ?_, late⟩
  rw [← hi, ← hW.instructions_eq, List.getElem?_take_of_lt (by omega)]

/-- Late corrections read at an earlier chart of the start. -/
theorem Retention.LateCorrectionsKeep.at_earlier {Z I V : Endpoint source} {B : Segment Z I V}
    (h : B.retention.LateCorrectionsKeep) {W : Endpoint source} (hW : W.Earlier I) {c : ℕ}
    (hc : W.instructions[c]? = some .adjust) (late : W.LateAt c) (a : ℕ) :
    (W.atStep c).KeepsInputsAt (W.atStep (c+1)) (I.n - Z.n) B.retention.freshFree a := by
  have lenW : W.instructions.length = W.path.length := by simp [Endpoint.instructions]
  have lt : c < W.path.length := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  have hcI : I.instructions[c]? = some .adjust := by
    rw [← hc, ← hW.instructions_eq, List.getElem?_take_of_lt lt]
  exact (h c hcI (late.of_earlier hW lt) a).congr (hW.atStep_le lt.le) (hW.atStep_le lt)

/-- The part of the start before an earlier stage keeps its late corrections. -/
theorem Retention.LateCorrectionsKeep.prefix {Z I V Y W W' : Endpoint source} {B : Segment Z I V}
    {Q : Segment Y W W'} (h : B.retention.LateCorrectionsKeep) (hW : W.Earlier I) (hY : Y.Earlier Z)
    (ins : B.retention.sameInsertion Q.retention) : Q.retention.LateCorrectionsKeep := by
  intro c hc late a
  obtain ⟨_, hkY⟩ := hY.counts
  obtain ⟨_, hkW⟩ := hW.counts
  have size : W.n - Y.n = I.n - Z.n := ins.2.2.2
  have fresh : Q.retention.freshFree = B.retention.freshFree := fresh_eq_of_heq hkY hkW ins.2.1
  rw [size, fresh]
  exact h.at_earlier hW hc late a

#print axioms Retention.CorrectionsKeepAdded.late
#print axioms Retention.LateCorrectionsKeep.at_earlier
#print axioms Retention.LateCorrectionsKeep.prefix

end Hilbert16.CleanRoom
