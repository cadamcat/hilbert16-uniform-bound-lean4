import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledChildInduction
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledEquationReads
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
import Hilbert16.CleanRoom.Calculus.ScheduledNonnegativeChildren
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledRebuildHead
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRoute
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The common equation geometry below the initial power

Rebuild the stored occurrences at a strictly smaller side power.
The same indexed equations then serve both the comparison graph
and the subsequent window estimates.
Source: `04-calculus.tex:197–241,663–694,795–869,927–953,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft Series
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k q v d : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {X : Fin v → PacketCore Tag F n b}

theorem ScheduledSourcedOn.below (stored : ScheduledSourcedOn V near order X)
    (fixed : ∃ U, CommonFrameRooms V U) (close : UsesPaidContinuations C)
    (operands : DerivativeRule.PreparedOperands C) (evolution : DirectWindowEvolution C)
    {p : ℝ} (low : 2 < p) (high : p < V.power) :
    ∃ area, ScheduledSourcedOn (V.atPower p low high.le) area order X ∧
      ∀ i, (X i).tree.array.IsPositive → ScalarGeometry (V.atPower p low high.le) (X i) := by
  obtain ⟨_, L, index, same, ⟨H⟩⟩ := stored
  obtain ⟨_, windows⟩ := fixed
  have all := H.atPowers close operands evolution windows
  obtain ⟨area, read⟩ := all.charts p low high.le
  refine ⟨area, ⟨_, L, index, same, read⟩, ?_⟩
  intro i
  rw [← same i]
  exact all.scalarBelow close operands low high (index i)

variable {u : Space q} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {service : ScheduledPreparedEvaluationService Y B}

set_option maxHeartbeats 2500000 in
theorem ScheduledPreparedEvaluationService.Sourced.squareBelow (sources : service.Sourced)
    (close : UsesPaidContinuations (Y 0).core) (operands : DerivativeRule.PreparedOperands (Y 0).core)
    (evolution : DirectWindowEvolution (Y 0).core)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y idx) :
    let S := Stage.system Y idx ready reg
    ∃ choice : PreparedSquareSheetSelection (S := S) service.chart.atFloor 0,
      Nonempty (SuccessorWindows choice) ∧ CommonEquationSelections S service.chart.atFloor := by
  intro S
  obtain ⟨_, stored, geometry⟩ := sources.stored.below sources.common close operands evolution
    service.chart.two_lt_floorPower service.chart.floorPower_lt
  obtain ⟨_, _, index, same, ⟨H⟩⟩ := stored
  obtain ⟨choice, selected⟩ := H.selectGraphAt (S := S) (index ∘ idx)
    (fun i => same (idx i)) (fun _ => H.equationReplies close operands _) (weight := 0) le_rfl
  refine ⟨choice, successorWindows_of_selection choice le_rfl H.law.windows selected, ?_⟩
  apply commonEquationSelections_of_gaps
  intro i
  exact (geometry (idx i) (ready.2.1 (idx i))).1

#print axioms ScheduledSourcedOn.below
#print axioms ScheduledPreparedEvaluationService.Sourced.squareBelow

end Hilbert16.CleanRoom.Route
