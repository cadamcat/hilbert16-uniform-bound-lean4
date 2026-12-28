import Hilbert16.CleanRoom.Calculus.PreparedCapCorrectionDisk
import Hilbert16.CleanRoom.Calculus.PreparedDependentDisk
import Hilbert16.CleanRoom.Calculus.PreparedDiskRescale
import Hilbert16.CleanRoom.Calculus.PreparedEntireCapRegimes
/-! # The prepared disk of a large capped gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set

/-- In the large uncapped regime the real cap bounds the terminal
exponential from below. The disk of the actual gap therefore preserves
the phase of the normalized cap argument.
Source: `02-flags.tex:305–322,426–447,519–532`. -/
theorem preparedCapLarge_bound_on_disk {L : ℂ → ℂ} {center : ℂ} {f x y C : ℝ}
    (fLarge : 2 ≤ f) (Cnonnegative : 0 ≤ C)
    (largeX : Real.exp (f / 2) ≤ x) (largeY : Real.exp (3 * f / 4) ≤ y)
    (power : ℕ) (rescaleFloor : (1 + Real.log 2) ^ power ≤ 1 + Real.log (f / 2))
    (analytic : AnalyticOnNhd ℂ L (closedBall center (1 / (1 + Real.log f) ^ power)))
    (bound : ∀ w ∈ closedBall center (1 / (1 + Real.log f) ^ power), ‖L w‖ ≤ C * f)
    (gapLarge : 1 ≤ y * (1 - Real.exp (-(x / y))))
    (cutoff : 2 * (1 + 8 * C) * (1 + |Real.log (1 / 2)|) ^ (power + 2) ≤
      1 + Real.log (y * (1 - Real.exp (-(x / y)))))
    (roomFloor : 4 ≤ 1 + Real.log (y * (1 - Real.exp (-(x / y))))) :
    let gap := y * (1 - Real.exp (-(x / y)))
    let E := closedBall center (1 / (1 + Real.log gap) ^ (power + 3))
    let X := fun w => (x : ℂ) * Complex.exp (w - center)
    let Y := fun w => (y : ℂ) * Complex.exp (L w - L center)
    ∀ z ∈ E, ‖Y z * (1 - Complex.exp (-(X z / Y z)))‖ ≤ 4 * Real.exp 1 * gap := by
  intro gap E X Y z hit
  have fOne : 1 ≤ f := (by norm_num : (1 : ℝ) ≤ 2).trans fLarge
  have halfOne : 1 ≤ f / 2 := by linarith only [fLarge]
  have xNonnegative := (Real.exp_pos (f / 2)).le.trans largeX
  have yPositive := (Real.exp_pos (3 * f / 4)).trans_le largeY
  have leading : 2 * Real.exp (f / 2) / 4 ≤ gap := by
    have := exp_half_terminal_le_twice_entireCap (zero_le_one.trans fOne) largeX largeY
    dsimp only [gap]
    linarith only [this]
  let L₄ := fun w => (4 : ℂ) * L w
  have fit : closedBall center (1 / (1 + Real.log (f / 2)) ^ (power + 1)) ⊆
      closedBall center (1 / (1 + Real.log f) ^ power) :=
    preparedLogDisk_rescale center fOne halfOne (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith) power rescaleFloor
  have analytic₄ : AnalyticOnNhd ℂ L₄ (closedBall center (1 / (1 + Real.log (f / 2)) ^ (power + 1))) :=
    fun w hw => analyticAt_const.mul (analytic w (fit hw))
  have bound₄ (w : ℂ) (hw : w ∈ closedBall center (1 / (1 + Real.log (f / 2)) ^ (power + 1))) :
      ‖L₄ w‖ ≤ (8 * C) * (f / 2) := by
    change ‖(4 : ℂ) * L w‖ ≤ _
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith only [mul_le_mul_of_nonneg_left (bound w (fit hw)) (show (0 : ℝ) ≤ 4 by norm_num)]
  have cut : 2 * (1 + 8 * C) * (1 + |Real.log (2 / 4)|) ^ (power + 1 + 1) ≤ 1 + Real.log gap := by
    convert cutoff using 2 <;> norm_num <;> omega
  have inside : z ∈ closedBall center (1 / (1 + Real.log gap) ^ (power + 1 + 2)) := by
    simpa only [show power + 1 + 2 = power + 3 by omega] using hit
  have adjusts := norm_laterLog_displacement_of_leadingValue (by norm_num : (0 : ℝ) < 2)
    (show 0 ≤ 8 * C by positivity) halfOne gapLarge (power + 1) leading cut analytic₄ bound₄ inside
  have close : ‖L z - L center‖ ≤ 1 / 4 := by
    change ‖(4 : ℂ) * L z - (4 : ℂ) * L center‖ ≤ 1 at adjusts
    rw [← mul_sub, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at adjusts
    linarith only [adjusts]
  have centerClose : ‖z - center‖ ≤ 1 / 4 := by
    have norm := mem_closedBall.mp hit
    rw [dist_eq_norm] at norm
    refine norm.trans ?_
    have pay : 4 ≤ (1 + Real.log gap) ^ (power + 3) := by
      have one : 1 ≤ 1 + Real.log gap := by linarith only [roomFloor]
      exact roomFloor.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ one (show 1 ≤ power + 3 by omega))
    exact one_div_le_one_div_of_le (by norm_num) pay
  exact norm_entireCap_of_small_displacement xNonnegative yPositive centerClose close

#print axioms preparedCapLarge_bound_on_disk

end Hilbert16.CleanRoom
