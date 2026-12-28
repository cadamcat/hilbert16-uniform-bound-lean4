import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledChartFormulaFormation
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistoryService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedFormula
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Route laws from the induction on sourced charts

Select one chart for each history. Its formula steps give the
original read and all the evaluations at that same order. The
regular square is then solved using the actual stored list and
the finite evaluations on their own cuts.
Source: `04-calculus.tex:184–241,662–694,927–939,1068–1105`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def SourcedFormulaHistories (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core},
    ScheduledPreparedRawStack source free Y B →
    ∃ (V : ServedChart (Y 0).core) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
      (∃ U, JointGrowth.CommonFrameRooms V U) ∧
      ScheduledSourcedOn V near order (fun i => (Y i).core) ∧ SourcedFormulaSteps V B order

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

structure ScheduledPreparedEvaluationService.Sourced (service : ScheduledPreparedEvaluationService Y B) : Prop where
  common : ∃ U, JointGrowth.CommonFrameRooms service.chart U
  stored : ScheduledSourcedOn service.chart service.near service.order (fun i => (Y i).core)
  evaluated : ∀ s fs valid, (service.evaluate s fs valid).Sourced

theorem SourcedFormulaHistories.formation (charts : SourcedFormulaHistories source) :
    ScheduledPreparedFormationOn source := by
  intro Tag m n k d F b free Y B stack f valid
  obtain ⟨V, near, order, _, ⟨_, _, index, same, ⟨H⟩⟩, laws⟩ := charts stack
  obtain ⟨read, _⟩ := laws.evaluate f valid _
    (ScheduledPreparedState.sourced_initial (B := B) stack.ready H index same)
  exact ⟨read.toReading⟩

theorem SourcedFormulaHistories.service (charts : SourcedFormulaHistories source)
    (history : ScheduledPreparedChain source free Y B) :
    ∃ service : ScheduledPreparedEvaluationService Y B, service.Sourced := by
  obtain ⟨V, near, order, common, stored, laws⟩ := charts (.start history)
  obtain ⟨_, _, index, same, ⟨H⟩⟩ := stored
  obtain ⟨service, chart, room, level, evaluated⟩ := laws.service history.ready H index same
  refine ⟨service, ?_, ?_, evaluated⟩
  · rwa [chart]
  rw [chart, room, level]
  exact ⟨_, _, index, same, ⟨H⟩⟩

def SourcedRegularSteps (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (H : ScheduledPreparedChain source free Y B)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (service : ScheduledPreparedEvaluationService Y B), service.Sourced →
    ∃ step : ScheduledPreparedRegularStep (Stage.system Y idx H.solverReady reg) Y B,
      ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
        (valid : ∀ i, Stage.wellFormed Y B (fs i)),
        ScheduledPreparedRawLibrary (d := d) (w := s) step.graph (service.evaluate s fs valid).evaluation.fields

theorem SourcedFormulaHistories.laws (charts : SourcedFormulaHistories source)
    (solve : SourcedRegularSteps source) : ScheduledPreparedRouteLaws source where
  formation := charts.formation
  solves H idx reg := by
    obtain ⟨service, sources⟩ := charts.service H
    obtain ⟨step, _⟩ := solve H idx reg service sources
    exact ⟨step⟩

#print axioms SourcedFormulaHistories.formation
#print axioms SourcedFormulaHistories.service
#print axioms SourcedFormulaHistories.laws

end Hilbert16.CleanRoom.Route
