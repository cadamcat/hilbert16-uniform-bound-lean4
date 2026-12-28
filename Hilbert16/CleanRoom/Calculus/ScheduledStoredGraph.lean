import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledEquationReads
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRoute
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The common comparison graph for the actual stored equations

An equation index selects an occurrence in the list of the stored
history. Repetition of an index uses that same occurrence. The
comparison and all later window selections refer to one square,
chosen before the later formula evaluations.
Source: `04-calculus.tex:197–241,663–694,795–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {service : ScheduledPreparedEvaluationService Y B}

theorem ScheduledPreparedEvaluationService.Sourced.storedGraph (sources : service.Sourced)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y idx)
    (bounded : ∀ {v : ℕ} {members : Fin v → FrameAtom (Y 0).core}
      (H : ScheduledSourcedChart service.chart service.near service.order members)
      (i : Fin v), (members i).core.tree.array.IsPositive → H.BoundedMember i)
    {weight : ℝ} (weight0 : 0 ≤ weight) :
    let S := Stage.system Y idx ready reg
    ∃ choice : PreparedSquareSheetSelection (S := S) service.chart weight,
      ChartWindowService service.chart ∧
        ∀ words, NativeWindowEquationSelections S service.chart.toWideChart choice.sheets.old
          choice.sheets.power words := by
  intro S
  obtain ⟨_, members, index, same, ⟨H⟩⟩ := sources.stored
  have pos (i : Fin q) : (members (index (idx i))).core.tree.array.IsPositive := by
    rw [same]
    exact ready.2.1 _
  obtain ⟨choice, selected⟩ := H.selectGraph (S := S) (index ∘ idx)
    (fun i => same (idx i)) (fun i => bounded H _ (pos i)) weight0
  exact ⟨choice, H.law.windows, selected⟩

#print axioms ScheduledPreparedEvaluationService.Sourced.storedGraph

end Hilbert16.CleanRoom.Route
