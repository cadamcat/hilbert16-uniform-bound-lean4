import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraInputs
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeInputs
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredOperations
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledNativeExtensions
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledReachedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedMemberData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRoute
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # The two extensions of the measured calculation

A single evaluation gives the requested reading. A regular square
selects a graph from the stored equations and records the slots on
that graph. Its evaluated lists use the same choice of sheets.
Source: `04-calculus.tex:184–241,623–694,927–953,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open JointGrowth.LaterWordsDraft
open scoped Hilbert16.CleanRoom.MeasuredCalculation

set_option maxHeartbeats 2600000 in
/-- The measured calculation is closed under formula formation and
regular implicit solution on the selected graph.
Source: `04-calculus.tex:184–241,927–953,1068–1105`. -/
theorem measuredExtensions : MeasuredExtensions where
  formula := by
    intro T l r j d G c Y B ready f valid
    obtain ⟨service, _⟩ := service_of_measured usesPaidContinuations preparedOperands
      directWindowEvolution algebraItems sourcePlanPreserves ready B
    let cut := service.evaluate 1 (fun _ => f) (fun _ => valid)
    exact ⟨cut.evaluation.state, cut.evaluation.selected 0, cut.evaluation.values 0⟩
  regular := by
    intro T l r j q d G c u Y B record idx ready reg
    have raw : ScheduledPreparedRawReady Y := ⟨record, ready.2.1 0, ready.2.2⟩
    obtain ⟨_, sources⟩ := service_of_measured usesPaidContinuations preparedOperands
      directWindowEvolution algebraItems sourcePlanPreserves raw B
    obtain ⟨step, _⟩ := sources.solvedMemberData idx ready reg
    exact ⟨step⟩

#print axioms measuredExtensions

end Hilbert16.CleanRoom.Route
