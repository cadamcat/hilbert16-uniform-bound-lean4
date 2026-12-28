import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledHeldInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Correcting an approximate stationary variation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- Subtract a lift of the residual physical variation. The lift
fixes the parameter. Its loss is paid in the precision of the
approximate variation, with one constant for the entire record.
Source: `05-elimination.tex:319–345,636–658,898–941`. -/
theorem scheduled_stationary {q : ℕ} (L : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k))
    (W : Space (D.n+D.k) →L[ℝ] Space q)
    {w A B K : ℝ} (pos : 0 < w) (low : w ≤ 1) (ha : 0 < A) (hb : 0 < B) (hk : 0 < K)
    {ξ : Fin (D.n+D.k)} {a N : ℕ} (inverse : ScheduledRecoversAt D E ξ L (B * (w^N)⁻¹))
    (forward : ‖W‖ ≤ A)
    {v : Space (D.n+D.k)} (frozen : ScheduledFrozen D v) (one : v ξ = 1)
    (fixed : ScheduledFrozen E (L v)) (residual : ‖L v‖ ≤ K * w^(a+N))
    {z : Space q} (error : ‖W v - z‖ ≤ K * w^(a+N)) :
    ∃ d, ScheduledFrozen D d ∧ d ξ = 1 ∧ L d = 0 ∧ ‖W d - z‖ ≤ (K + A*(B*K)) * w^a := by
  obtain ⟨u, held, zero, eq, cap⟩ := inverse _ fixed
  have move : ‖u‖ ≤ B*K * w^a := by
    refine cap.trans ((mul_le_mul_of_nonneg_left residual (by positivity)).trans_eq ?_)
    rw [pow_add]
    field_simp
  refine ⟨v-u, fun i => ?_, ?_, ?_, ?_⟩
  · rw [Pi.sub_apply, frozen i, held i, sub_zero]
  · rw [Pi.sub_apply, one, zero, sub_zero]
  · rw [map_sub, eq, sub_self]
  · rw [map_sub, sub_right_comm, add_mul, mul_assoc A]
    exact (norm_sub_le _ _).trans (add_le_add (error.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one pos.le low (by omega)) hk.le))
      ((W.le_of_opNorm_le forward _).trans (mul_le_mul_of_nonneg_left move ha.le)))


#print axioms scheduled_stationary

end Hilbert16.CleanRoom.Route
