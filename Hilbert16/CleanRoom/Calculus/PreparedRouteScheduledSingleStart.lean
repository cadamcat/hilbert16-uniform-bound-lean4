import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleOrigin
/-! # The initial estimate before the first active change -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift

variable {q : ℕ} (X : ScheduledActiveRows V.lower q)

theorem initial_ready (uncut : H.endpoint.NoCut) :
    ∃ Q : V.Past V.lower, Q.clock = id ∧ ∀ ρ : ℕ → ℝ, (∀ᶠ a in atTop, 0 < ρ a) →
      Q.PaidIn ρ ∧ (Q.square (initialRows X) X.vary X.unit X.frozen).Conditioned ρ 0 := by
  obtain ⟨Q, clock, paid, equal⟩ := initial_square X uncut
  refine ⟨Q, clock, ?_⟩
  intro ρ pos
  constructor
  · refine ⟨0, 0, paid _, ?_⟩
    filter_upwards with a
    simp [monomialValue]
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [pos] with a ha
    rw [equal a, ContinuousLinearMap.inverse_id, pow_zero, inv_one, mul_one]
    exact ⟨ha, ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩, ContinuousLinearMap.norm_id_le⟩

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
