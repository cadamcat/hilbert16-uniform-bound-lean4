import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledMeasureBelow
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredSlots
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledRegularCuts
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRoute
import Hilbert16.CleanRoom.Calculus.ScheduledStoredBelow
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The measured graph for the stored and evaluated lists

Select one graph from the stored equations. Its estimates use
the stored list at the identity cut and the evaluated lists on
their actual restrictions. The original equation indices remain
in the first part of each evaluated list.
Source: `04-calculus.tex:197–241,663–694,927–953,1068–1105`. -/

set_option autoImplicit false
open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft Series
open Hilbert16.CleanRoom.PacketFormula Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {service : ScheduledPreparedEvaluationService Y B}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
theorem ScheduledPreparedEvaluationService.Sourced.measured (sources : service.Sourced)
    (close : ∀ {L : Type} {r : ℕ} {x : Space r} (C : PacketCore L F r x), UsesPaidContinuations C)
    (operands : ∀ {L : Type} {r : ℕ} {x : Space r} (C : PacketCore L F r x), DerivativeRule.PreparedOperands C)
    (evolution : ∀ {L : Type} {r : ℕ} {x : Space r} (C : PacketCore L F r x), DirectWindowEvolution C)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y idx)
    (symbols : SymbolKeepsEntry (contextSymbols (Stage.system Y idx ready reg))) :
    let S := Stage.system Y idx ready reg
    ∃ choice : PreparedSquareSheetSelection (S := S) service.chart.atFloor 0,
      MeasuredGraph choice Y ∧
        ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
          (valid : ∀ i, Stage.wellFormed Y B (fs i)),
          MeasuredGraph choice (service.evaluate s fs valid).evaluation.fields := by
  intro S
  obtain ⟨choice, ⟨windows⟩, equations⟩ := sources.squareBelow (close _) (operands _) (evolution _) idx ready reg
  refine ⟨choice, ?_, ?_⟩
  · refine windows.measureBelow (raw := Y) (cut := PacketRestriction.refl (Y 0).core)
      (p := service.chart.power) (low := service.chart.room) (high := le_rfl) sources.common equations
      sources.stored (close _) (operands _) (evolution _) ?_ ?_ symbols evolution close operands
    · exact fun c => ⟨idx c, ⟨(Y (idx c)).core.ordinaryDomain_open, (Y (idx c)).core.ordinary_contains,
        (Y (idx c)).core.freeDomain_open, fun x hx => ((Y (idx c)).core.real_domain_product x).mpr hx⟩,
        (recut_self _ _).symm⟩
    · exact ⟨0, ⟨(Y 0).core.ordinaryDomain_open, (Y 0).core.ordinary_contains, (Y 0).core.freeDomain_open,
        fun x hx => ((Y 0).core.real_domain_product x).mpr hx⟩, (recut_self _ _).symm⟩
  intro s fs valid
  let ev := service.evaluate s fs valid
  letI : NeZero (d + 1 + s) := ⟨by omega⟩
  exact windows.measureBelow (raw := ev.evaluation.fields) (cut := ev.evaluation.context)
    (p := ev.power) (low := ev.lower) (high := ev.upper) sources.common equations
    (sources.evaluated s fs valid) (close _) (operands _) (evolution _)
    (fun r => ⟨Fin.castAdd s (idx r), ev.evaluation.stored_core (idx r)⟩)
    ⟨Fin.castAdd s 0, ev.evaluation.stored_core 0⟩ symbols evolution close operands

#print axioms ScheduledPreparedEvaluationService.Sourced.measured

end Hilbert16.CleanRoom.Route
