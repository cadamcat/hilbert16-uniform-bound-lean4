import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # A linear bound of the logarithm away from zero -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. For `x ≥ 1`: `0 ≤ log x ≤ x - 1 ≤ 2x` (`Real.log_nonneg`,
`Real.log_le_sub_one_of_pos`). For `1/2 ≤ x < 1`: `log x < 0` and
`-log x = log x⁻¹ ≤ x⁻¹ - 1 ≤ 2x` since `1 - x ≤ 2x²` for `x ≥ 1/2` (`Real.log_inv`,
`div_le_iff₀`, `nlinarith`). Conclude with `abs_le`. -/
/-- Away from zero the logarithm is at most twice its argument in modulus. -/
theorem abs_log_le_two_mul {x : ℝ} (hx : 1 / 2 ≤ x) : |Real.log x| ≤ 2 * x := by
  have hxpos : 0 < x := by linarith
  by_cases h : 1 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    calc
      Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
      _ ≤ 2 * x := by nlinarith
  · have hxle : x ≤ 1 := le_of_not_ge h
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hxle
    rw [abs_of_nonpos hlog]
    have hinvlog : Real.log x⁻¹ ≤ x⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    have hlogbound : -Real.log x ≤ x⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact hinvlog
    have hinvbound : x⁻¹ - 1 ≤ 2 * x := by
      have hmul : 1 ≤ (1 + 2 * x) * x := by
        nlinarith [sq_nonneg (x - 1 / 2)]
      have hinv : x⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ hxpos).2 hmul
      linarith
    exact hlogbound.trans hinvbound

end Hilbert16.AdditiveA
