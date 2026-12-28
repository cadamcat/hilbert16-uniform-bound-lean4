import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMatrix
/-! # Power cost of the full inverse -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open ContinuousLinearMap Hilbert16.Blueprint Hilbert16.EliminationNumerics

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def scheduledInverseCost (K c : ℝ) :=
  let B := 4 * c⁻¹ * (1 + K * (2 * K))
  max (2 * K * (1 + K * B)) B

private theorem scheduled_inverse_power {w c K a b d : ℝ}
    (pos : 0 < w) (unit : w ≤ 1) (hc : 0 < c) (hk : 0 ≤ K) (N : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (inv : a ≤ 2 * (K * (w^N)⁻¹)) (column : b ≤ K * (w^N)⁻¹) (row : d ≤ K * (w^N)⁻¹) :
    let M := 4 * (c*w)⁻¹ * (1 + d*a)
    max (a * (1 + b*M)) M ≤ scheduledInverseCost K c * (w^(4*N+1))⁻¹ := by
  intro M
  let L := (w^N)⁻¹
  let B := 4 * c⁻¹ * (1 + K * (2*K))
  have hl : 1 ≤ L := (one_le_inv₀ (pow_pos pos _)).mpr (pow_le_one₀ pos.le unit)
  have hw : 1 ≤ w⁻¹ := (one_le_inv₀ pos).mpr unit
  have P : 0 < L := zero_lt_one.trans_le hl
  have Q : 0 < B := by unfold B; positivity
  have low : 0 ≤ M := by unfold M; positivity
  have p2 : 1 ≤ L^2 := one_le_pow₀ hl
  have hM : M ≤ B * (L^2 * w⁻¹) := by
    calc
      M ≤ 4 * (c*w)⁻¹ * (L^2 + (K * L) * (2 * (K * L))) := by
        unfold M
        exact mul_le_mul_of_nonneg_left (add_le_add p2
          (mul_le_mul row inv ha (by positivity))) (by positivity)
      _ = _ := by unfold B; rw [mul_inv]; ring
  have rhs : (w^(4*N+1))⁻¹ = L^4 * w⁻¹ := by
    unfold L
    rw [pow_succ, mul_inv, Nat.mul_comm 4 N, pow_mul, inv_pow]
  have h3 : 1 ≤ L^3 * w⁻¹ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hw
  change _ ≤ max (2 * K * (1 + K * B)) B * _
  rw [rhs, max_mul_of_nonneg _ _ (by positivity)]
  refine max_le_max ?_ (hM.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by decide : 2 ≤ 4)) (by positivity)) Q.le))
  calc
    _ ≤ 2 * (K * L) * (L^3 * w⁻¹ + K * L * (B * (L^2 * w⁻¹))) :=
      mul_le_mul inv (add_le_add h3 (mul_le_mul column hM low (by positivity))) (by positivity) (by positivity)
    _ = _ := by ring

/-- All entries of the inverse pay the same exponent, determined
by the lower inverse and the two off-diagonal blocks before the
accuracy is chosen. Source: `05-elimination.tex:374–388`. -/
theorem scheduled_compensated_power (Y : E × ℝ →L[ℝ] E) (W : E × ℝ →L[ℝ] ℝ)
    {w c K : ℝ} (pos : 0 < w) (unit : w ≤ 1) (hc : 0 < c) (hk : 0 ≤ K) (N : ℕ)
    (regular : (Y ∘L inl ℝ E ℝ).IsInvertible)
    (inv : ‖(Y ∘L inl ℝ E ℝ).inverse‖ ≤ 2 * (K * (w^N)⁻¹))
    (column : ‖Y (0, 1)‖ ≤ K * (w^N)⁻¹) (row : ‖W ∘L inl ℝ E ℝ‖ ≤ K * (w^N)⁻¹)
    (lower : c*w / 4 ≤ |W (scheduledCompensation Y)|) :
    (Y.prod W).IsInvertible ∧
      ‖(Y.prod W).inverse‖ ≤ scheduledInverseCost K c * (w^(4*N+1))⁻¹ := by
  obtain ⟨good, bound⟩ := scheduled_compensated_inverse Y W regular (mul_pos hc pos) lower
  exact ⟨good, bound.trans (scheduled_inverse_power pos unit hc hk N (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) inv column row)⟩

#print axioms scheduled_compensated_power

end Hilbert16.CleanRoom.Route
