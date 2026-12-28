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
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ComparedHistoryIdentity
import Hilbert16.CleanRoom.Tools.ComparedHistoryMove
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistorySteps
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # Corresponding replay without any product cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V : Endpoint source} {i : Instruction}

set_option backward.isDefEq.respectTransparency false in
/-- The extra cut-admission receipt is needed only for a product
cut occurring in the actual chronological suffix. -/
theorem ActualStep.comparedAlong (step : ActualStep U V i) (calculus : Packages.FormulaPacketClosure source)
    (narrow : (∃ (n k : ℕ) (O : Set (Space n)) (W : Set (Space k)), i = .narrow O W) →
      Endpoint.ComparedStepAlong U V i) : Endpoint.ComparedStepAlong U V i := by
  cases step
  case absorb f adm ok pos can =>
    exact ((U.history.compared_store calculus f adm ok pos can).withSelection).along
  case move l c M ok points =>
    exact (U.history.compared_move calculus M ok points).along
  case solve Tag M K l q d G c u Y B H idx reg ok s strict along =>
    exact H.compared_solve calculus idx reg ok s strict along
  case adjust offset small fixed ok =>
    exact ((U.history.compared_adjust offset small fixed ok).withSelection).along
  case narrow O W cut points =>
    exact narrow ⟨_,_,O,W,rfl⟩
  case select s strict =>
    exact ((U.history.compared_subsequence s strict).withSelection).along

#print axioms ActualStep.comparedAlong

end Hilbert16.CleanRoom
