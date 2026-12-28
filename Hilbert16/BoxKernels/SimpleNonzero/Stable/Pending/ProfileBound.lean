import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.TerminalModels Set

/- Proof sketch. For real `e`, `‖Complex.exp (Complex.log z * e)‖ = Real.exp (e * Real.log ‖z‖)`
(`Complex.norm_exp`, `Complex.re_mul_ofReal` or `Complex.mul_re` with `(e : ℂ).im = 0`,
`Complex.log_re`). Start profile, `e ≤ 0`, `z = complexActionTime w` with `‖z‖ ≥ 1/2`:
`Real.log ‖z‖ ≥ -Real.log 2`, so `e * Real.log ‖z‖ ≤ -e * Real.log 2 = |e| * Real.log 2 ≤ |e|`
(`Real.log_two_lt_d9` or `Real.log_le_sub_one_of_pos` gives `log 2 ≤ 1`). End profile, `0 < e`,
`z = complexActionEndRatio w` with `‖z‖ ≤ 2`, `z ≠ 0` (positive real part, `hw.2`): `Real.log ‖z‖ ≤
Real.log 2 ≤ 1`, so `e * Real.log ‖z‖ ≤ e = |e|`. Conclude with `Real.exp_le_exp`. -/
/-- The anchored complex action powers are bounded by `exp |e|` where the
coordinate has norm at least `1/2` and the end ratio norm at most `2`. -/
theorem complex_action_profile_bound {w : (ℂ × ℂ) × ℂ} (hw : w ∈ complexActionProfileDomain)
    (hy : (1 / 2 : ℝ) ≤ ‖complexActionTime w‖) (hr : ‖complexActionEndRatio w‖ ≤ 2) (e : ℝ) :
    (e ≤ 0 → ‖complexActionStartProfile e w‖ ≤ Real.exp |e|) ∧
      (0 < e → ‖complexActionEndProfile e w‖ ≤ Real.exp |e|) := by
  have hlog_two : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hypos : (0 : ℝ) < ‖complexActionTime w‖ := by
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hy
  have hratio_pos : (0 : ℝ) < ‖complexActionEndRatio w‖ := by
    exact lt_of_lt_of_le hw.2
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  constructor
  · intro he
    unfold complexActionStartProfile
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.log_re]
    apply Real.exp_le_exp.mpr
    have hlog_low : -Real.log 2 ≤ Real.log ‖complexActionTime w‖ := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hy
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hhalf] at h
      exact h
    calc
      Real.log ‖complexActionTime w‖ * e ≤ (-Real.log 2) * e :=
        mul_le_mul_of_nonpos_right hlog_low he
      _ = |e| * Real.log 2 := by rw [abs_of_nonpos he]; ring
      _ ≤ |e| * 1 := mul_le_mul_of_nonneg_left hlog_two (abs_nonneg e)
      _ = |e| := by ring
  · intro he
    unfold complexActionEndProfile
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.log_re]
    apply Real.exp_le_exp.mpr
    have hlog_high : Real.log ‖complexActionEndRatio w‖ ≤ Real.log 2 :=
      Real.log_le_log hratio_pos hr
    calc
      Real.log ‖complexActionEndRatio w‖ * e ≤ Real.log 2 * e :=
        mul_le_mul_of_nonneg_right hlog_high (le_of_lt he)
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right hlog_two (le_of_lt he)
      _ = |e| := by rw [abs_of_pos he]; ring

end Hilbert16.BoxKernels
