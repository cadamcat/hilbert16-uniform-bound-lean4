import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterApply
/-! # The visible conditioning at the root of the center monomial -/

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

variable {q N : ℕ}

theorem ConditionedAt.change {R : V.Past E} {ρ σ : ℕ → ℝ} {a : ℕ} (h : R.ConditionedAt q ρ N)
    (pos : ∀ᶠ j in atTop, 0 < σ j) (le : ∀ᶠ j in atTop, σ j ^ a ≤ ρ j) :
    R.ConditionedAt q σ (a*N) := by
  obtain ⟨den, W, cover, cond⟩ := h
  exact ⟨den.change pos le, W, cover, change_conditioning W cond pos le⟩

private theorem unit_lower {ρ f : ℕ → ℝ} (pos : ∀ a, 0 < ρ a) (small : Tendsto ρ atTop (𝓝 0))
    {c : ℝ} (ne : c ≠ 0) {j : ℕ} (limit : Tendsto (fun a => f a / ρ a ^ j) atTop (𝓝 c)) :
    ∀ᶠ a in atTop, ρ a ^ (j+1) ≤ |f a| := by
  have hc := abs_pos.mpr ne
  filter_upwards [small.eventually (ge_mem_nhds (half_pos hc)),
    limit.abs.eventually (le_mem_nhds (half_lt_self hc))] with a low high
  rw [abs_div, abs_of_pos (pow_pos (pos a) _), le_div_iff₀ (pow_pos (pos a) _)] at high
  rw [pow_succ, mul_comm]
  exact (mul_le_mul_of_nonneg_right low (pow_pos (pos a) _).le).trans high

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
