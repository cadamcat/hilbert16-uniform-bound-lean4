import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
/-! # Visibility and negligibility through normalization -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)

theorem visible {δ : NumericalWidth} (sees : Visible δ G.normalized) :
    Visible (alongFloor δ U.clock U.strict)
      (scheduledSamples U.chain.endpoint (Fin.last (d+1))) := by
  obtain ⟨K, hK, bound⟩ := sees
  refine ⟨K, hK, ?_⟩
  filter_upwards [U.strict.tendsto_atTop.eventually bound] with a ha
  exact ha.trans_eq (congrArg (fun r : ℝ => |r|) (U.normalized_samples a).symm)

theorem negligible {δ : NumericalWidth} (small : FloorNegligible δ G.normalized) :
    FloorNegligible (alongFloor δ U.clock U.strict)
      (scheduledSamples U.chain.endpoint (Fin.last (d+1))) := by
  intro K
  filter_upwards [U.strict.tendsto_atTop.eventually (small K)] with a ha
  exact (congrArg norm (U.normalized_samples a)).trans_le ha

theorem transverse (simple : p = 1) :
    ScheduledTransverse U.chain.endpoint (Fin.last (d+1)) := by
  subst p
  refine ⟨U.germ, U.analytic, Fin.last n, rfl, U.coefficient, ?_, ?_⟩
  · have h := U.lower 0 one_pos
    rw [iteratedFDeriv_zero_apply] at h
    exact h
  · have h := U.top
    rw [iteratedFDeriv_one_apply] at h
    exact h

theorem first_visible (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (simple : p = 1) (order : G.Order p)
    {δ : NumericalWidth} (sees : Visible δ (scheduledSamples H.endpoint i)) :
    ScheduledTransverse U.chain.endpoint (Fin.last (d+1)) ∧ Visible (alongFloor δ U.clock U.strict)
      (scheduledSamples U.chain.endpoint (Fin.last (d+1))) :=
  ⟨U.transverse simple, U.visible (G.visible formation uncut order sees).2⟩

theorem first_negligible (simple : p = 1)
    {δ : NumericalWidth} (sees : Visible δ G.factor) (small : FloorNegligible δ (scheduledSamples H.endpoint i)) :
    ScheduledTransverse U.chain.endpoint (Fin.last (d+1)) ∧ FloorNegligible (alongFloor δ U.clock U.strict)
      (scheduledSamples U.chain.endpoint (Fin.last (d+1))) :=
  ⟨U.transverse simple, U.negligible (G.negligible sees small)⟩

end ScheduledDirection


end Hilbert16.CleanRoom.Route
