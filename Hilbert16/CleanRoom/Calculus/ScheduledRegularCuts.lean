import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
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
import Hilbert16.CleanRoom.Calculus.ScheduledCutInduction
import Hilbert16.CleanRoom.Calculus.ScheduledGraphSlots
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRoute
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The common regular step from the cuts of the selected graph

The stored list uses the identity restriction. Each evaluated list
has its original fields at the initial indices, on a restriction of the
same chart. Its equations and context therefore come from precisely
those indices, including repeated equations and an empty formula list.
Source: `04-calculus.tex:197–241,623–652,663–694,927–953,1068–1105`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {choice : PreparedSquareSheetSelection (S := S) V 0}

def RecordsScheduledCuts (choice : PreparedSquareSheetSelection (S := S) V 0) : Prop :=
  ∀ {v : ℕ} [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {cut : PacketRestriction S.context (raw 0).core} {order : ℕ} {near : ℕ → Set (ComplexSpace (n + q))}
    {p : ℝ} {low : 2 < p} {high : p ≤ V.power},
    ScheduledSourcedOn ((V.atPower p low high).restrict cut) near order (fun e => (raw e).core) →
    CarriesEquations P raw → CarriesContext S raw → RecordedGraphSlots choice raw

variable {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {service : ScheduledPreparedEvaluationService Y B}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
theorem ScheduledPreparedEvaluationService.Sourced.regular (sources : service.Sourced)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y idx)
    (choice : PreparedSquareSheetSelection (S := Stage.system Y idx ready reg) service.chart 0)
    (solve : RecordsScheduledCuts choice) :
    ∃ step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B,
      ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
        (valid : ∀ i, Stage.wellFormed Y B (fs i)),
        ScheduledPreparedRawLibrary (d := d) (w := s) step.graph (service.evaluate s fs valid).evaluation.fields := by
  apply RecordedGraphSlots.step (choice := choice) service ready.2.1 rfl
  · apply solve (raw := Y) (cut := PacketRestriction.refl (Y 0).core)
      (p := service.chart.power) (low := service.chart.room) (high := le_rfl) sources.stored
    · exact fun c => ⟨idx c, ⟨(Y (idx c)).core.ordinaryDomain_open, (Y (idx c)).core.ordinary_contains,
        (Y (idx c)).core.freeDomain_open, fun x hx => ((Y (idx c)).core.real_domain_product x).mpr hx⟩,
        (recut_self _ _).symm⟩
    · exact ⟨0, ⟨(Y 0).core.ordinaryDomain_open, (Y 0).core.ordinary_contains, (Y 0).core.freeDomain_open,
        fun x hx => ((Y 0).core.real_domain_product x).mpr hx⟩, (recut_self _ _).symm⟩
  · intro s fs valid
    let ev := service.evaluate s fs valid
    letI : NeZero (d + 1 + s) := ⟨by omega⟩
    exact solve (raw := ev.evaluation.fields) (cut := ev.evaluation.context)
      (p := ev.power) (low := ev.lower) (high := ev.upper) (sources.evaluated s fs valid)
      (fun r => ⟨Fin.castAdd s (idx r), ev.evaluation.stored_core (idx r)⟩)
      ⟨Fin.castAdd s 0, ev.evaluation.stored_core 0⟩

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {root : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness root.core} {source : RootCertificate root A}

theorem sourcedRegularSteps_of_cuts
    (close : ∀ {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
      (C : PacketCore Tag F n b), UsesPaidContinuations C)
    (operands : ∀ {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
      (C : PacketCore Tag F n b), DerivativeRule.PreparedOperands C)
    (cuts : ∀ {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
      {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {V : ServedChart S.context}
      {choice : PreparedSquareSheetSelection (S := S) V 0}, SuccessorWindows choice → RecordsScheduledCuts choice) :
    SourcedRegularSteps source := by
  intro Tag m n k q d F b u free Y B H idx reg service sources
  obtain ⟨choice, ⟨windows⟩⟩ := sources.successorWindows (close _) (operands _) idx H.solverReady reg
    (weight := 0) le_rfl
  exact sources.regular idx H.solverReady reg choice (cuts windows)

#print axioms ScheduledPreparedEvaluationService.Sourced.regular
#print axioms sourcedRegularSteps_of_cuts

end Hilbert16.CleanRoom.Route
