import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
/-! # Scheduled records along reached charts -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
variable {q w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}

variable {old : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open JointGrowth.LaterWordsDraft PacketFormula Route

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Each constructor after a start transports the scheduled record of
the actual stored fields. Source: `04-calculus.tex:185–241,662–673,1068–1087`. -/
theorem ScheduledPreparedChain.ready (H : ScheduledPreparedChain source free Y B) : ScheduledPreparedRawReady Y := by
  refine ⟨?_, H.solverReady.2.1 0, H.solverReady.2.2⟩
  induction H with
  | start _ _ scheduled => exact scheduled
  | startRetested _ scheduled => exact scheduled
  | absorb _ _ _ read _ _ => exact read.stored_rawReady.1
  | move _ _ step _ => exact step.prepared
  | narrow _ _ _ prepared cut _ => exact cut.scheduledRecorded prepared
  | implicit _ _ _ _ step _ => exact step.prepared.1
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ _ ih => exact ih

/-- Raw pullbacks keep the selected context positive even when one
of the other slots has a negative exponent.
Source: `04-calculus.tex:191–209,210–241,1068–1087`. -/
theorem ScheduledPreparedRawStack.ready (H : ScheduledPreparedRawStack source free Y B) : ScheduledPreparedRawReady Y := by
  induction H with
  | start history => exact history.ready
  | store _ _ _ read _ => exact read.stored_rawReady
  | move _ _ step ih => exact step.ready ih.2.1
  | narrow _ _ _ prepared cut _ => exact cut.scheduledRawReady prepared
  | subsequence _ _ _ ih => exact ih

end Hilbert16.CleanRoom
