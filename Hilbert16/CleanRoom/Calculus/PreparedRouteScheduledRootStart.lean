import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.PreparedRoutePassiveRootTest
/-! # The recorded initial and retested roots of a finite history -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagSequences Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A}

namespace ScheduledRootRecords

/-- The selected initial singleton starts the history of the same
recipe with all its original free coordinates.
Source: `04-calculus.tex:1107–1127`; `05-elimination.tex:618–625`. -/
def start (records : ScheduledRootRecords recipe) (uniform : UniformRootLaws P.core)
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) :
    ScheduledPreparedChain (recipe.certificate uniform) (OrderIso.refl (Fin k)).toOrderEmbedding
      (d := 0) (fun _ : Fin 1 => prepareUniform P uniform.uniform) A :=
  .start (.initial positive record) rfl records.initial

end ScheduledRootRecords
end Hilbert16.CleanRoom.Route

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {RootTag : Type} {m₀ k₀ n₀ m k : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField RootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Tag : Type} {n d : ℕ} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Each step keeps the scheduled record of its actual slots.
Changing the reference sequence alone preserves the entire list.
Source: `04-calculus.tex:185–241,1068–1144`. -/
theorem recorded (history : ScheduledPreparedChain source free Y B) :
    ScheduledPreparedRecorded (Y 0).core (fun i => (Y i).core) := by
  induction history with
  | start _ _ scheduled => exact scheduled
  | startRetested _ scheduled => exact scheduled
  | absorb _ _ _ read _ _ => exact read.stored_rawReady.1
  | move _ _ step _ => exact step.prepared
  | narrow _ _ _ prepared cut _ => exact (cut.scheduledRawReady prepared).1
  | implicit _ _ _ _ step _ => exact step.prepared.1
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ _ ih => exact ih

theorem rawReady (history : ScheduledPreparedChain source free Y B) :
    ScheduledPreparedRawReady Y :=
  ⟨history.recorded, history.solverReady.2.1 0, history.solverReady.2.2⟩

end Hilbert16.CleanRoom.ScheduledPreparedChain
