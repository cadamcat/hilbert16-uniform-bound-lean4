import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionEvaluations
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionPreparedEvaluations
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.PacketCalculus.OutputEstimatesPendingRooms
/-! # Prepared function evaluations retaining ordinary-domain samples -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The full ordinary-domain evaluator on any stronger prepared input. Its
raw domains retain every original sample admitted by the ordinary function,
including samples outside the angular rooms.
Source: 04-calculus.tex:95–158,210–241,623–652. -/
abbrev Input.evaluation (I : Input n b) (P : RealPacketField Tag F n b)
    {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T) :
    PacketEvaluation (I.core P) (T.weaken ((I.refines R).trans hPO)) :=
  ComplexContinuation.functionPreparedEvaluation I P hPO T E

/-- The same retained-domain evaluator at the fixed preparation. -/
abbrev Input.evaluate (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) (T : PacketTest F n b (I.prepare R))
    (E : PacketEvaluation P.core T) :
    PacketEvaluation (I.core P) (T.weaken (I.refines R)) :=
  ComplexContinuation.functionPreparedEvaluate I P R T E

/-- The same retained-domain evaluator on any base test the preparation refines, placed on the
overlay of the demand onto the base request. -/
abbrev Input.evaluateOn (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparedOverlayEvaluate P.core (I.core P) I.prepare I.refines :=
  fun R _ hPO T E =>
    (ComplexContinuation.functionPreparedInputEvaluation I P hPO T E).evaluation.weaken
      (PacketRequest.overlay_refines_right ((I.refines R).trans hPO))

end Hilbert16.OrdinaryPacketPackages.FunctionSource
