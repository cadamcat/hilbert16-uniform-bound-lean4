import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.Pending.AnalyticStepBound
import Hilbert16.OneRateLayers.Pending.AnalyticStepDecay
/-!
# The holomorphic step is doubly exponentially close to one for large real part

On the strip `|Im v| ≤ π/4` with `Re v ≥ 0`, the holomorphic step differs from `1` by at most
`2 exp (-√2 sinh (Re v))`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

/-- A real number of absolute value at most `π / 4` has cosine at least `√2 / 2`. -/
private lemma cos_ge_sqrt_two_div_two_of_abs_le_nearOne {b : ℝ} (hb : |b| ≤ Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ Real.cos b := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg b)
    (by linarith [Real.pi_pos]) hb
  rw [Real.cos_pi_div_four, Real.cos_abs] at h
  exact h

/-- The real part of `-2 sinh v` is `-2 sinh (Re v) cos (Im v)`. -/
private lemma re_neg_two_sinh_nearOne (v : ℂ) :
    (-2 * Complex.sinh v).re = -2 * Real.sinh v.re * Real.cos v.im := by
  have hW : -2 * Complex.sinh v = Complex.exp (-v) - Complex.exp v := by
    rw [Complex.sinh]; ring
  rw [hW, Complex.sub_re, Complex.exp_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
    Real.cos_neg, Real.sinh_eq]
  ring

/-- **The step near one.** For `|Im v| ≤ π/4` and `0 ≤ Re v`,
`‖analyticStepC v - 1‖ ≤ 2 exp (-(√2 sinh (Re v)))`.

Proof sketch. With `e := exp (-2 sinh v)`, `analyticStepC v - 1 = -e / (1 + e)`.
`Re (-2 sinh v) = -2 sinh (Re v) cos (Im v) ≤ -√2 sinh (Re v)` since `sinh (Re v) ≥ 0` and
`cos (Im v) ≥ √2/2` (`re_im_neg_two_mul_sinh`, `sqrt_two_div_two_le_cos_of_abs_le` of
Pending/AnalyticStepDecay.lean, or their analogues in Pending/AnalyticStepBound.lean), so
`‖e‖ ≤ exp (-√2 sinh (Re v)) ≤ 1`; and `‖1 + e‖ ≥ 1/2` exactly as in the case `Re v ≥ 0` of
`norm_analyticStepC_le` (Pending/AnalyticStepBound.lean). Hence `‖e / (1 + e)‖ ≤ 2 ‖e‖`.
Source: `07-regular.tex:511–526` (the interpolating weights are one up to doubly exponential errors
below the optimal order). -/
theorem norm_analyticStepC_sub_one_le {v : ℂ} (hv : |v.im| ≤ Real.pi / 4) (hre : 0 ≤ v.re) :
    ‖analyticStepC v - 1‖ ≤ 2 * Real.exp (-(Real.sqrt 2 * Real.sinh v.re)) := by
  have hcos := cos_ge_sqrt_two_div_two_of_abs_le_nearOne hv
  have hsinh : 0 ≤ Real.sinh v.re := Real.sinh_nonneg_iff.mpr hre
  -- the modulus of the exponential factor
  have hnormE : ‖Complex.exp (-2 * Complex.sinh v)‖ ≤
      Real.exp (-(Real.sqrt 2 * Real.sinh v.re)) := by
    rw [Complex.norm_exp, re_neg_two_sinh_nearOne]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hcos hsinh]
  set e : ℂ := Complex.exp (-2 * Complex.sinh v) with he
  have hstep : analyticStepC v = 1 / (1 + e) := rfl
  have hbound : ‖analyticStepC v - 1‖ ≤ 2 * ‖e‖ := by
    by_cases h0 : 1 + e = 0
    · -- degenerate case: the step vanishes and `e = -1` has modulus one
      have he1 : e = -1 := by linear_combination h0
      have hval : analyticStepC v = 0 := by rw [hstep, h0, div_zero]
      rw [hval, zero_sub, norm_neg, he1, norm_neg, norm_one]
      norm_num
    · have hpos : 0 < ‖1 + e‖ := norm_pos_iff.mpr h0
      -- the lower bound `1/2 ≤ ‖1 + e‖` comes from the bound on the step
      have hden : 1 / 2 ≤ ‖1 + e‖ := by
        have h := norm_analyticStepC_le hv
        rw [hstep, norm_div, norm_one, div_le_iff₀ hpos] at h
        linarith
      have hid : analyticStepC v - 1 = -e / (1 + e) := by
        rw [hstep, div_sub_one h0]
        ring
      rw [hid, norm_div, norm_neg, div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left hden (norm_nonneg e)]
  linarith [hbound, hnormE]

end Hilbert16.OneRateLayers
