import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! Quantitative logarithm bounds for compatible first-band lifts.
Source: 03-separation.tex:413–422. -/

namespace Hilbert16.PackageProofs.HolomorphicProxies

/-- The principal logarithm is bounded by twice the displacement from one
on the closed half-unit disk about one. -/
theorem norm_log_le_two_mul_norm_sub_one {q : ℂ} (hq : ‖q - 1‖ ≤ (1 : ℝ) / 2) :
    ‖Complex.log q‖ ≤ 2 * ‖q - 1‖ := by
  have hsmall : ‖q - 1‖ < 1 := hq.trans_lt (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 0 hsmall
  have heq : (1 : ℂ) + (q - 1) = q := by ring
  have hbound : ‖Complex.log q‖ ≤ ‖q - 1‖ / (1 - ‖q - 1‖) := by
    simpa [heq, Complex.logTaylor, div_eq_mul_inv] using h
  apply hbound.trans
  rw [div_le_iff₀ (show 0 < 1 - ‖q - 1‖ by linarith)]
  nlinarith [mul_nonneg (norm_nonneg (q - 1)) (sub_nonneg.mpr hq)]

end Hilbert16.PackageProofs.HolomorphicProxies
