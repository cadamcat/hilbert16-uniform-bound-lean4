import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionSectionPrefix
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # The common clock of an immediate zero section

The selection of an admitted regime precedes its ordinary zero
section. The section itself keeps the anchor index unchanged.
Source: `05-elimination.tex:233–245,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
private theorem actual_section_index {instr : Instruction} (actual : ActualStep I J instr) {a : ℕ}
    (kind : instr = .restrict a) (h : I.Earlier J) : I.indexAt J h = id := by
  cases actual <;> try cases kind
  case move =>
    rename_i l c M ok points
    exact I.history.move_indexAt M ok points h

/-- The immediate physical zero section keeps the common anchor
clock, including each nonzero transverse physical anchor that was
selected before restriction. -/
theorem SectionOf.index_id (h : SectionOf I J) : I.indexAt J h.2.2.2.1 = id := by
  obtain ⟨read,prior⟩ := Segment.last_instruction h.2.2.2.1 h.2.2.2.2
  have actual := J.each_actual _ _ read
  rw [prior,show J.path.length-1+1 = J.path.length by
    have := Endpoint.one_step_length h.2.2.2.2
    omega,J.atStep_length] at actual
  exact actual_section_index actual rfl h.2.2.2.1

#print axioms SectionOf.index_id

end Hilbert16.CleanRoom
