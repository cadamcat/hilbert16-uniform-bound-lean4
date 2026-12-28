import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticFormula
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticJetEntry
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledRecordedSeed
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedAlgebra
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedFormula
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRoute
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
/-! # Evaluation on the measured product

Restore the initial marked list on its retained frame. The analytic
operation uses two smaller powers. Its larger one supplies the gap and
derivative estimates, and the smaller one serves the appended list.
Source: `04-calculus.tex:184–241,407–432,494–537,623–673,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft PacketFormula PositiveAnalytic
open scoped Hilbert16.CleanRoom.MeasuredCalculation

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ}
  (close : ∀ C : PacketCore Tag F n b, UsesPaidContinuations C)
  (operands : ∀ C : PacketCore Tag F n b, DerivativeRule.PreparedOperands C)
  (evolution : ∀ C : PacketCore Tag F n b, DirectWindowEvolution C)
  (algebra : ∀ P : RealPacketField Tag F n b, AlgebraItems P)
  (preserves : ∀ C : PacketCore Tag F n b, SourcePlanPreserves C)

include close operands evolution algebra preserves

set_option maxHeartbeats 3200000 in
theorem formulaSteps_of_frame (common : ∃ U, CommonFrameRooms V U) :
    SourcedFormulaSteps V B order := by
  refine SourcedFormulaSteps.of_algebra common (fun S _ => algebra (S.fields 0)) ?_
  intro S source s g U args slots wf reads
  obtain ⟨zone, fixed⟩ := common
  apply source.analyticOfCharts close operands evolution fixed wf slots reads
  intro K v chart L old regime A coeff H rm free c pick ordinary context input positive value domain
  obtain ⟨_, _, _, _, _, area, next⟩ := old.analyticJetEntry (close _) (operands _) c pick H rm free
    ordinary context input positive (preserves _)
  exact ⟨chart.atFloor.floorPower, chart.atFloor.two_lt_floorPower,
    chart.atFloor.floorPower_lt.le.trans chart.floorPower_lt.le, area, next⟩

set_option maxHeartbeats 2600000 in
theorem service_of_measured (ready : ScheduledPreparedRawReady Y) (anchors : PacketRegimeWitness (Y 0).core) :
    ∃ service : ScheduledPreparedEvaluationService Y anchors, service.Sourced := by
  obtain ⟨chart, area, level, common, stored⟩ := sourcedOn_of_recorded ready.1
    (close _) (operands _) (evolution _) anchors
  have steps : SourcedFormulaSteps chart anchors level :=
    formulaSteps_of_frame close operands evolution algebra preserves common
  obtain ⟨_, _, index, same, ⟨H⟩⟩ := stored
  obtain ⟨service, eq, room, orderEq, evaluated⟩ := steps.service ready H index same
  refine ⟨service, ?_, ?_, evaluated⟩
  · rwa [eq]
  rw [eq, room, orderEq]
  exact ⟨_, _, index, same, ⟨H⟩⟩

#print axioms formulaSteps_of_frame
#print axioms service_of_measured

end Hilbert16.CleanRoom.Route
