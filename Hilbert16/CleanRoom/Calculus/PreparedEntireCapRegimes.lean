import Hilbert16.CleanRoom.Calculus.PreparedEntireCapCorrection
import Hilbert16.CleanRoom.Calculus.PreparedEntireCapDisk
/-! # The two analytic regimes of the retained cap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

private theorem norm_scaled_exp (x : ℝ) (nonnegative : 0 ≤ x) (h : ℂ) :
    ‖(x : ℂ) * Complex.exp h‖ = x * Real.exp h.re := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonnegative, Complex.norm_exp]

/-- At small uncapped size relative to the terminal logarithm, the
real tuning bound leaves a logarithmic margin throughout the child's
prepared disk. Source: `02-flags.tex:305–322,426–447,519–532`. -/
theorem norm_entireCap_small_ratio {x y f : ℝ} {h b : ℂ}
    (xNonnegative : 0 ≤ x) (fLarge : 2 ≤ f)
    (smallX : x ≤ Real.exp (f / 2)) (largeY : Real.exp (3 * f / 4) ≤ y)
    (moveX : ‖h‖ ≤ 1 / 8) (moveY : ‖b‖ ≤ f / 8) :
    ‖((x : ℂ) * Complex.exp h) / ((y : ℂ) * Complex.exp b)‖ ≤ Real.exp (-(f / 16)) := by
  have yPositive := (Real.exp_pos (3 * f / 4)).trans_le largeY
  have hRe : h.re ≤ 1 / 8 :=
    (le_abs_self h.re).trans ((Complex.abs_re_le_norm h).trans moveX)
  have bRe : -(f / 8) ≤ b.re :=
    (abs_le.mp ((Complex.abs_re_le_norm b).trans moveY)).1
  have xSize : x * Real.exp h.re ≤ Real.exp (f / 2 + 1 / 8) := by
    rw [Real.exp_add]
    exact mul_le_mul smallX (Real.exp_le_exp.mpr hRe) (Real.exp_pos _).le (Real.exp_pos _).le
  have ySize : Real.exp (5 * f / 8) ≤ y * Real.exp b.re := by
    rw [show 5 * f / 8 = 3 * f / 4 + -(f / 8) by ring, Real.exp_add]
    exact mul_le_mul largeY (Real.exp_le_exp.mpr bRe) (Real.exp_pos _).le yPositive.le
  rw [norm_div, norm_scaled_exp x xNonnegative, norm_scaled_exp y yPositive.le]
  calc
    _ ≤ Real.exp (f / 2 + 1 / 8) / Real.exp (5 * f / 8) :=
      div_le_div₀ (by positivity) xSize (Real.exp_pos _) ySize
    _ ≤ _ := by
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith only [fLarge])

/-- When both real cap terms are above the logarithmic cutoff, their
minimum already pays an exponentially large part of the terminal
scale. Source: `02-flags.tex:305–322,426–447,519–532`. -/
theorem exp_half_terminal_le_twice_entireCap {x y f : ℝ} (fNonnegative : 0 ≤ f)
    (largeX : Real.exp (f / 2) ≤ x) (largeY : Real.exp (3 * f / 4) ≤ y) :
    Real.exp (f / 2) / 2 ≤ y * (1 - Real.exp (-(x / y))) := by
  have yPositive := (Real.exp_pos (3 * f / 4)).trans_le largeY
  have xNonnegative := (Real.exp_pos (f / 2)).le.trans largeX
  have small : Real.exp (f / 2) ≤ min x y :=
    le_min largeX ((Real.exp_le_exp.mpr (by linarith only [fNonnegative])).trans largeY)
  exact (div_le_div_of_nonneg_right small (by norm_num)).trans
    (min_le_twice_real_entireCap xNonnegative yPositive)

/-- Bounded absolute variation of the two logarithms keeps the cap
argument in the decaying half-plane and controls the complex cap by
its real value. Source: `02-flags.tex:426–447,519–532`. -/
theorem norm_entireCap_of_small_displacement {x y : ℝ} {h b : ℂ}
    (xNonnegative : 0 ≤ x) (yPositive : 0 < y)
    (moveX : ‖h‖ ≤ 1 / 4) (moveY : ‖b‖ ≤ 1 / 4) :
    let X := (x : ℂ) * Complex.exp h
    let Y := (y : ℂ) * Complex.exp b
    ‖Y * (1 - Complex.exp (-(X / Y)))‖ ≤ 4 * Real.exp 1 * (y * (1 - Real.exp (-(x / y)))) := by
  intro X Y
  have yNe : (y : ℂ) ≠ 0 := by exact_mod_cast yPositive.ne'
  have YNe : Y ≠ 0 := mul_ne_zero yNe (Complex.exp_ne_zero _)
  have ratio : X / Y = ((x / y : ℝ) : ℂ) * Complex.exp (h - b) := by
    dsimp only [X, Y]
    rw [Complex.exp_sub, Complex.ofReal_div, mul_div_mul_comm]
  have im : |(h - b).im| ≤ Real.pi / 2 := by
    have triangle := abs_sub h.im b.im
    rw [Complex.sub_im]
    linarith only [triangle, (Complex.abs_im_le_norm h).trans moveX,
      (Complex.abs_im_le_norm b).trans moveY, Real.pi_gt_three]
  have cos : 0 ≤ Real.cos (h - b).im := by
    obtain ⟨low, high⟩ := abs_le.mp im
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [low], high⟩
  have realRatio : 0 ≤ (X / Y).re := by
    rw [ratio, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    exact mul_nonneg (div_nonneg xNonnegative yPositive.le) (mul_nonneg (Real.exp_pos _).le cos)
  have smallX : ‖X‖ ≤ Real.exp 1 * x := by
    rw [show ‖X‖ = x * Real.exp h.re from norm_scaled_exp x xNonnegative h, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [(le_abs_self h.re).trans ((Complex.abs_re_le_norm h).trans moveX)])) xNonnegative
  have smallY : ‖Y‖ ≤ Real.exp 1 * y := by
    rw [show ‖Y‖ = y * Real.exp b.re from norm_scaled_exp y yPositive.le b, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [(le_abs_self b.re).trans ((Complex.abs_re_le_norm b).trans moveY)])) yPositive.le
  have bound : min ‖X‖ ‖Y‖ ≤ Real.exp 1 * min x y := by
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    exact min_le_min smallX smallY
  have cap := min_le_twice_real_entireCap xNonnegative yPositive
  calc
    _ ≤ 2 * min ‖X‖ ‖Y‖ := norm_entireCap_le_min YNe (Or.inl realRatio)
    _ ≤ _ := by
      have pay := mul_le_mul_of_nonneg_left cap (show 0 ≤ 4 * Real.exp 1 by positivity)
      linarith only [mul_le_mul_of_nonneg_left bound (show (0 : ℝ) ≤ 2 by norm_num), pay]

#print axioms norm_entireCap_small_ratio
#print axioms exp_half_terminal_le_twice_entireCap
#print axioms norm_entireCap_of_small_displacement

end Hilbert16.CleanRoom
