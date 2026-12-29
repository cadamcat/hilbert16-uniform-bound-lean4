import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRoomIn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDispatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
/-! # The common free inputs of the center and the transverse graph -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}

namespace ScheduledEvenCenter.VisibleCall

variable (V : C.VisibleCall)

theorem lower_uncut (uncut : H.endpoint.NoCut) : V.lower.NoCut := by
  simp only [lower, ScheduledDerivativeSection.history, ScheduledDerivativeSection.ambient,
    ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨⟨⟨uncut, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩

end ScheduledEvenCenter.VisibleCall

end Hilbert16.CleanRoom.Route
