import Hilbert16.CleanRoom.Calculus.PreparedLogDiskVariation
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
/-! # Common finite jet bounds in a prepared logarithmic disk -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- A bound proportional to the real logarithm or gap on a disk of
reciprocal polylogarithmic radius pays every derivative of a prescribed
finite order on the concentric half-disk. Source:
`02-flags.tex:369–385,413–424,508–550`. -/
theorem norm_iteratedDeriv_le_of_preparedLogDisk {g : ℂ → ℂ} {center z : ℂ} {scale C : ℝ}
    (scaleOne : 1 ≤ scale) (Cnonneg : 0 ≤ C) (power order : ℕ)
    (analytic : AnalyticOnNhd ℂ g (closedBall center (1 / (1 + Real.log scale) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log scale) ^ power), ‖g w‖ ≤ C * scale)
    (inside : z ∈ closedBall center (1 / (1 + Real.log scale) ^ power / 2))
    (r : ℕ) (hr : r ≤ order) :
    ‖iteratedDeriv r g z‖ ≤ ((order.factorial : ℝ) * C * 2 ^ order) * scale *
      (1 + Real.log scale) ^ (power * order) := by
  let L := 1 + Real.log scale
  let R := 1 / L ^ power
  have one : 1 ≤ L := by
    dsimp only [L]
    linarith only [Real.log_nonneg scaleOne]
  have Lpos := zero_lt_one.trans_le one
  have rPos : 0 < R := by dsimp only [R]; positivity
  have covers : closedBall z (R / 2) ⊆ closedBall center R := by
    intro w hit
    apply mem_closedBall.mpr
    exact (dist_triangle w z center).trans
      (by linarith only [mem_closedBall.mp hit, mem_closedBall.mp inside])
  have cauchy := norm_iteratedDeriv_le_of_closedBall (half_pos rPos)
    ((analytic.mono covers).differentiableOn) (fun w hit => bound w (covers hit)) r
  have inverse : (R / 2)⁻¹ = 2 * L ^ power := by
    dsimp only [R]
    rw [inv_div, div_div_eq_mul_div, div_one]
  have base : 1 ≤ 2 * L ^ power := by
    linarith only [one_le_pow₀ (n := power) one]
  have factors : (r.factorial : ℝ) ≤ (order.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hr
  have count := pow_le_pow_right₀ base hr
  refine cauchy.trans ?_
  rw [div_eq_mul_inv, ← inv_pow, inverse]
  calc
    _ ≤ ((order.factorial : ℝ) * (C * scale)) * (2 * L ^ power) ^ order :=
      mul_le_mul (mul_le_mul_of_nonneg_right factors (mul_nonneg Cnonneg (zero_le_one.trans scaleOne)))
        count (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

#print axioms norm_iteratedDeriv_le_of_preparedLogDisk

end Hilbert16.CleanRoom
