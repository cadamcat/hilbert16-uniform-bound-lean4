import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Square roots near a positive square
-/

noncomputable section

namespace Hilbert16.OneRateLayers



/- Proof sketch. With `v := w ^ (1/2 : ℂ)`: `v ^ 2 = w` (`Complex.cpow_natCast`, `← Complex.cpow_mul`, or `Complex.cpow_ofNat_inv_pow`), `Re v ≥ 0` (principal branch: `Complex.cpow_def`, argument of `w` halved lies in `(-π/2, π/2]`). Then `w - r^2 = (v - r)(v + r)` and `‖v + r‖ ≥ Re (v + r) ≥ r > 0`, so `‖v - r‖ ≤ ‖w - r^2‖ / r`. The hypothesis is not needed beyond `0 < r`. -/
/-- The principal square root of a complex number squares back to it. -/
private theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow w 2

/-- The principal square root of a complex number has nonnegative real part. -/
private theorem cpow_half_re_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  by_cases hw : w = 0
  · rw [hw, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)]
    simp
  · have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      rw [Complex.mul_im, Complex.log_im]
      simp
      ring
    rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re, him]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · linarith [Complex.neg_pi_lt_arg w]
    · linarith [Complex.arg_le_pi w]

/-- The principal square root of a complex number near a positive square `r^2` is within `‖w - r^2‖ / r` of `r`. -/
theorem norm_cpow_half_sub_le (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖w ^ (1 / 2 : ℂ) - r‖ ≤ ‖w - (r : ℂ) ^ 2‖ / r := by
  have hsq : (w ^ (1 / 2 : ℂ)) ^ 2 = w := cpow_half_sq w
  have hre : 0 ≤ (w ^ (1 / 2 : ℂ)).re := cpow_half_re_nonneg w
  have hfac : w - (r : ℂ) ^ 2 = (w ^ (1 / 2 : ℂ) - r) * (w ^ (1 / 2 : ℂ) + r) := by
    linear_combination -hsq
  have hplus : r ≤ ‖w ^ (1 / 2 : ℂ) + r‖ := by
    calc r ≤ (w ^ (1 / 2 : ℂ) + r).re := by
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith
      _ ≤ ‖w ^ (1 / 2 : ℂ) + r‖ := Complex.re_le_norm _
  rw [le_div_iff₀ hr, hfac, norm_mul]
  exact mul_le_mul_of_nonneg_left hplus (norm_nonneg _)

end Hilbert16.OneRateLayers
