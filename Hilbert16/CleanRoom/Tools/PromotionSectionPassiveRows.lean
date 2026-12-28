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
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PromotionSectionPrefix
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # Passive added row germs on the actual zero section

The zero section removes the final ordinary variable, leaving the
entire added passive block fixed. Its row identities remain exact
along every real regime of the projected chart. Source:
`04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} {e : ℕ} {f : Space e → ℝ}

set_option backward.isDefEq.respectTransparency false in
private theorem actual_section_row {instr : Instruction} (actual : ActualStep I J instr) {a : ℕ}
    (kind : instr = .restrict a) (size : e ≤ a) (i : Fin I.m) (row : RowAlong I.field.core e f i) :
    ∃ j : Fin J.m, j.val = i.val ∧ RowAlong J.field.core e f j := by
  cases actual <;> try cases kind
  case move =>
    rename_i l c M ok points
    have keeps : KeepsFirst e M.instruction := by
      rw [kind]
      exact size
    obtain ⟨he,first⟩ := move_first M row.choose keeps
    exact ⟨i,rfl,row.move M ok he first⟩

/-- The immediate lower section keeps each specified passive row,
regardless of the parent's physical transverse value. -/
theorem SectionOf.passive_row (h : SectionOf I J) (size : e ≤ J.n) (i : Fin I.m) (row : RowAlong I.field.core e f i) :
    ∃ j : Fin J.m, j.val = i.val ∧ RowAlong J.field.core e f j := by
  obtain ⟨read,prior⟩ := Segment.last_instruction h.2.2.2.1 h.2.2.2.2
  have actual := J.each_actual _ _ read
  rw [prior,show J.path.length-1+1 = J.path.length by
    have := Endpoint.one_step_length h.2.2.2.2
    omega,J.atStep_length] at actual
  exact actual_section_row actual rfl size i row

#print axioms SectionOf.passive_row

end Hilbert16.CleanRoom
