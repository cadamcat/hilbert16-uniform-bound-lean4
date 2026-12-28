import Mathlib.Analysis.Complex.Exponential
import Hilbert16.CleanRoom.Calculus.PreparedEntireCapRate
/-! # Bounds for the analytic cap on prepared disks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- An entire capped increment is bounded by twice the smaller
summand when the exponential either has a small argument or lies
in its decaying half-plane. Source: `02-flags.tex:426–447,519–532`. -/
theorem norm_entireCap_le_min {x y : ℂ} (yNe : y ≠ 0)
    (phase : 0 ≤ (x / y).re ∨ ‖x / y‖ ≤ 1) :
    ‖y * (1 - Complex.exp (-(x / y)))‖ ≤ 2 * min ‖x‖ ‖y‖ := by
  have yPos : 0 < ‖y‖ := norm_pos_iff.mpr yNe
  by_cases small : ‖x / y‖ ≤ 1
  · have xLeY : ‖x‖ ≤ ‖y‖ := by
      rwa [norm_div, div_le_one yPos] at small
    have remainder := Complex.norm_exp_sub_one_le (x := -(x / y)) (by simpa only [norm_neg] using small)
    rw [norm_mul, min_eq_left xLeY, norm_sub_rev]
    calc
      _ ≤ ‖y‖ * (2 * ‖x / y‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [norm_neg] using remainder) yPos.le
      _ = _ := by rw [norm_div]; field_simp [yPos.ne'] <;> ring
  · have right := phase.resolve_right small
    have yLeX : ‖y‖ ≤ ‖x‖ := by
      rw [norm_div] at small
      have hh := (lt_div_iff₀ yPos).mp (lt_of_not_ge small)
      simpa only [one_mul] using hh.le
    have expBound : ‖Complex.exp (-(x / y))‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr right)
    rw [norm_mul, min_eq_right yLeX]
    calc
      _ ≤ ‖y‖ * (‖(1 : ℂ)‖ + ‖Complex.exp (-(x / y))‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) yPos.le
      _ ≤ ‖y‖ * 2 := by rw [norm_one]; exact mul_le_mul_of_nonneg_left (by linarith only [expBound]) yPos.le
      _ = _ := mul_comm _ _

/-- The real entire capped gap is at least half the smaller summand.
Together with the complex bound this gives the scale for Cauchy
estimates in each cap regime. Source: `02-flags.tex:426–447,519–532`. -/
theorem min_le_twice_real_entireCap {x y : ℝ} (xNonnegative : 0 ≤ x) (yPositive : 0 < y) :
    min x y / 2 ≤ y * (1 - Real.exp (-(x / y))) := by
  let r := x / y
  have rNonnegative : 0 ≤ r := div_nonneg xNonnegative yPositive.le
  have denom : 0 < 1 + r := by positivity
  have fraction : r / (1 + r) ≤ 1 - Real.exp (-r) := by
    apply (div_le_iff₀ denom).mpr
    have paid := mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) (Real.exp_pos (-r)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at paid
    linarith only [paid]
  have balance : y * r = x := by dsimp only [r]; field_simp
  change min x y / 2 ≤ y * (1 - Real.exp (-r))
  by_cases xLeY : x ≤ y
  · have rSmall : r ≤ 1 := (div_le_one yPositive).mpr xLeY
    have half : r / 2 ≤ r / (1 + r) :=
      div_le_div_of_nonneg_left rNonnegative denom (by linarith only [rSmall])
    rw [min_eq_left xLeY]
    calc
      _ = y * (r / 2) := by rw [← mul_div_assoc, balance]
      _ ≤ _ := mul_le_mul_of_nonneg_left (half.trans fraction) yPositive.le
  · have rLarge : 1 ≤ r := (le_div_iff₀ yPositive).mpr (by simpa only [one_mul] using (le_of_not_ge xLeY))
    have half : 1 / 2 ≤ r / (1 + r) := (le_div_iff₀ denom).mpr (by linarith only [rLarge])
    rw [min_eq_right (le_of_not_ge xLeY)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (half.trans fraction) yPositive.le

#print axioms norm_entireCap_le_min
#print axioms min_le_twice_real_entireCap

end Hilbert16.CleanRoom
