import Batteries.Tactic.OpenPrivate
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
/-! # Gaussian values at scaled imaginary heights -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open private exp_quarter_le_two re_neg_sq_gauss
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

/- Use Complex.norm_exp and compute the real part of the negative square.
It is delta^2 * im(z)^2 - delta^2 * (re(z)-center)^2, at most 1/4
under the scaled-height hypothesis. Finish with exp_quarter_le_two from
the existing Gaussian estimates. There is no absolute height-one premise. -/
/-- The Gaussian stays within two when its scaled imaginary height is small.
Source: 04-calculus.tex:745–754,775–779. -/
theorem norm_gaussian_le_two_of_scaled_height (delta center : ℝ) (z : ℂ)
    (hheight : |delta * z.im| ≤ 1 / 2) :
    ‖Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2)‖ ≤ 2 := by
  rw [Complex.norm_exp, re_neg_sq_gauss z center delta]
  refine (Real.exp_le_exp.2 ?_).trans exp_quarter_le_two
  have hsq : delta ^ 2 * z.im ^ 2 ≤ 1 / 4 := by
    have hpow : |delta * z.im| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hheight 2
    rw [sq_abs] at hpow
    have hmul : (delta * z.im) ^ 2 = delta ^ 2 * z.im ^ 2 := by ring
    have hquarter : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    linarith
  linarith [hsq, mul_nonneg (sq_nonneg delta) (sq_nonneg (z.re - center))]

end Hilbert16.OrdinaryPacketPackages
