import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInventory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Changing the width in the center estimates -/

set_option autoImplicit false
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

variable {R} {ρ σ : ℕ → ℝ} {a : ℕ}

/-- A fixed power comparison suffices for changing the lower
width to the transverse width. Both the denominator list and
the lower inverse exponent precede the requested accuracy.
Source: `05-elimination.tex:750–759,784–816,818–834`. -/
theorem Denominators.change (cost : R.Denominators ρ)
    (pos : ∀ᶠ j in atTop, 0 < σ j) (le : ∀ᶠ j in atTop, σ j ^ a ≤ ρ j) :
    R.Denominators σ := by
  intro γ used neg
  obtain ⟨N, hN⟩ := cost γ used neg
  refine ⟨a*N, ?_⟩
  filter_upwards [pos, le, hN] with j hj bound old
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_pos hj _).le bound _).trans old

theorem change_conditioning {q N : ℕ} (W : Lower E R.position q) (cost : W.Conditioned ρ N)
    (pos : ∀ᶠ j in atTop, 0 < σ j) (le : ∀ᶠ j in atTop, σ j ^ a ≤ ρ j) :
    W.Conditioned σ (a*N) := by
  obtain ⟨K, hK, bound⟩ := cost
  refine ⟨K, hK, ?_⟩
  filter_upwards [pos, le, bound] with j hj low old
  refine ⟨hj, old.2.1, old.2.2.trans (mul_le_mul_of_nonneg_left ?_ hK.le)⟩
  rw [pow_mul]
  exact inv_anti₀ (pow_pos (pow_pos hj _) N) (pow_le_pow_left₀ (pow_pos hj _).le low N)

theorem rescale {b : ℝ} (hb : 0 < b) (positive : ∀ j, 0 < ρ j)
    (small : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ j in atTop, (ρ j / b) ^ 2 ≤ ρ j := by
  filter_upwards [small.eventually (ge_mem_nhds (pow_pos hb 2))] with j hj
  rw [div_pow, div_le_iff₀ (pow_pos hb 2)]
  exact (sq _).trans_le (mul_le_mul_of_nonneg_left hj (positive j).le)

#print axioms Denominators.change
#print axioms change_conditioning
#print axioms rescale

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
