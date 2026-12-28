import Hilbert16.CleanRoom.Calculus.PreparedEntireCapDisk
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskJets
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
/-! # The small-ratio part of the analytic cap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.OneRateLayers.PathSupply

/-- Subtracting the explicit uncapped term leaves an error quadratic
in the normalized cap argument. Source: `02-flags.tex:426–447,519–532`. -/
theorem norm_entireCap_sub_uncapped {x y : ℂ} (yNe : y ≠ 0) (small : ‖x / y‖ ≤ 1) :
    ‖y * (1 - Complex.exp (-(x / y))) - x‖ ≤ ‖x‖ * ‖x / y‖ := by
  have identity : y * (1 - Complex.exp (-(x / y))) - x =
      -(y * (Complex.exp (-(x / y)) - 1 - (-(x / y)))) := by
    field_simp [yNe] <;> ring
  have bound := Complex.norm_exp_sub_one_sub_id_le (x := -(x / y)) (by simpa only [norm_neg] using small)
  rw [identity, norm_neg, norm_mul]
  calc
    _ ≤ ‖y‖ * ‖-(x / y)‖ ^ 2 := mul_le_mul_of_nonneg_left bound (norm_nonneg y)
    _ = ‖x‖ * ‖x / y‖ := by
      rw [norm_neg, norm_div]
      field_simp [norm_ne_zero_iff.mpr yNe]

/-- On the terminal child's disk, the logarithmic margin suppresses the
cap correction in every prescribed derivative. The explicit uncapped
exponential is kept outside the Cauchy estimate.
Source: `02-flags.tex:426–447,519–532`. -/
theorem norm_entireCapCorrection_jet_on_disk {x y : ℂ → ℂ} {center z : ℂ}
    {r scale decay : ℝ} (radius : 0 < r) (scaleNonnegative : 0 ≤ scale)
    (decayNonnegative : 0 ≤ decay)
    (xAnalytic : AnalyticOnNhd ℂ x (closedBall center r))
    (yAnalytic : AnalyticOnNhd ℂ y (closedBall center r))
    (yNonzero : ∀ w ∈ closedBall center r, y w ≠ 0)
    (xBound : ∀ w ∈ closedBall center r, ‖x w‖ ≤ scale)
    (ratio : ∀ w ∈ closedBall center r, ‖x w / y w‖ ≤ Real.exp (-decay))
    (inside : z ∈ closedBall center (r / 2)) (order : ℕ) :
    ‖iteratedDeriv order (fun w => y w * (1 - Complex.exp (-(x w / y w))) - x w) z‖ ≤
      (order.factorial : ℝ) * (scale * Real.exp (-decay)) / (r / 2) ^ order := by
  let correction (w : ℂ) := y w * (1 - Complex.exp (-(x w / y w))) - x w
  have analytic : AnalyticOnNhd ℂ correction (closedBall center r) := by
    intro w hit
    have div := (xAnalytic w hit).div (yAnalytic w hit) (yNonzero w hit)
    exact ((yAnalytic w hit).mul (analyticAt_const.sub div.neg.cexp')).sub (xAnalytic w hit)
  have size (w : ℂ) (hit : w ∈ closedBall center r) :
      ‖correction w‖ ≤ scale * Real.exp (-decay) := by
    have small : ‖x w / y w‖ ≤ 1 := (ratio w hit).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr decayNonnegative))
    exact (norm_entireCap_sub_uncapped (yNonzero w hit) small).trans
      (mul_le_mul (xBound w hit) (ratio w hit) (norm_nonneg _) scaleNonnegative)
  have covers : closedBall z (r / 2) ⊆ closedBall center r := by
    intro w hit
    apply mem_closedBall.mpr
    exact (dist_triangle w z center).trans
      (by linarith only [mem_closedBall.mp hit, mem_closedBall.mp inside])
  exact norm_iteratedDeriv_le_of_closedBall (half_pos radius)
    ((analytic.mono covers).differentiableOn) (fun w hit => size w (covers hit)) order

#print axioms norm_entireCap_sub_uncapped
#print axioms norm_entireCapCorrection_jet_on_disk

end Hilbert16.CleanRoom
