import Hilbert16.CleanRoom.Calculus.PreparedExponentialDisk
/-! # Changing the real scale of a prepared logarithmic disk -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set

/-- A fixed comparison factor between positive real logarithms is
absorbed by one extra power of the logarithmic disk radius.
Source: `02-flags.tex:409–424,449–467,508–529`. -/
theorem preparedLogDisk_rescale (center : ℂ) {f g K : ℝ} (fLarge : 1 ≤ f) (gLarge : 1 ≤ g)
    (constant : 1 ≤ K) (comparison : f ≤ K * g) (power : ℕ)
    (floor : (1 + Real.log K) ^ power ≤ 1 + Real.log g) :
    closedBall center (1 / (1 + Real.log g) ^ (power + 1)) ⊆
      closedBall center (1 / (1 + Real.log f) ^ power) := by
  let L := 1 + Real.log g
  let A := 1 + Real.log K
  have Kpos := zero_lt_one.trans_le constant
  have gPos := zero_lt_one.trans_le gLarge
  have Lpos : 0 < L := by dsimp only [L]; linarith only [Real.log_nonneg gLarge]
  have enlarge := Real.log_le_log (zero_lt_one.trans_le fLarge) comparison
  rw [Real.log_mul Kpos.ne' gPos.ne'] at enlarge
  have base : 1 + Real.log f ≤ A * L := by
    have product := mul_nonneg (Real.log_nonneg constant) (Real.log_nonneg gLarge)
    dsimp only [A, L]
    nlinarith only [enlarge, product]
  have le : (1 + Real.log f) ^ power ≤ L ^ (power + 1) := calc
    _ ≤ (A * L) ^ power := pow_le_pow_left₀ (by linarith only [Real.log_nonneg fLarge]) base _
    _ = A ^ power * L ^ power := mul_pow _ _ _
    _ ≤ L * L ^ power := mul_le_mul_of_nonneg_right floor (pow_nonneg Lpos.le _)
    _ = _ := by rw [pow_succ]; ring
  exact closedBall_subset_closedBall (one_div_le_one_div_of_le
    (by have := Real.log_nonneg fLarge; positivity) le)

#print axioms preparedLogDisk_rescale

end Hilbert16.CleanRoom
