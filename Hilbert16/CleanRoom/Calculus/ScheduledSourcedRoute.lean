import Hilbert16.CleanRoom.Calculus.ScheduledSourcedFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistoryService
/-! # Route laws from the induction on sourced charts

Select one chart for each history. Its formula steps give the
original read and all the evaluations at that same order. The
regular square is then solved using the actual stored list and
the finite evaluations on their own cuts.
Source: `04-calculus.tex:184–241,662–694,927–939,1068–1105`. -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

structure ScheduledPreparedEvaluationService.Sourced (service : ScheduledPreparedEvaluationService Y B) : Prop where
  common : ∃ U, JointGrowth.CommonFrameRooms service.chart U
  stored : ScheduledSourcedOn service.chart service.near service.order (fun i => (Y i).core)
  evaluated : ∀ s fs valid, (service.evaluate s fs valid).Sourced

end Hilbert16.CleanRoom.Route
