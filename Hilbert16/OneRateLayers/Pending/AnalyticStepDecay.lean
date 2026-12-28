import Hilbert16.OneRateLayers.AnalyticStep
/-!
# Doubly exponential decay of the complex step
-/

noncomputable section

namespace Hilbert16.OneRateLayers



/-- A real number of absolute value at most `π / 4` has cosine at least `√2 / 2`. -/
private lemma sqrt_two_div_two_le_cos_of_abs_le {b : ℝ} (hb : |b| ≤ Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ Real.cos b := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg b)
    (by linarith [Real.pi_pos]) hb
  rw [Real.cos_pi_div_four, Real.cos_abs] at h
  exact h

/-- Real and imaginary parts of `-2 sinh v`, for `v = a + ib`. -/
private lemma re_im_neg_two_mul_sinh (v : ℂ) :
    (-2 * Complex.sinh v).re = -2 * Real.sinh v.re * Real.cos v.im ∧
      (-2 * Complex.sinh v).im = -2 * Real.cosh v.re * Real.sin v.im := by
  have hW : -2 * Complex.sinh v = Complex.exp (-v) - Complex.exp v := by
    rw [Complex.sinh]; ring
  constructor
  · rw [hW, Complex.sub_re, Complex.exp_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
      Real.cos_neg, Real.sinh_eq]
    ring
  · rw [hW, Complex.sub_im, Complex.exp_im, Complex.exp_im, Complex.neg_re, Complex.neg_im,
      Real.sin_neg, Real.cosh_eq]
    ring

/-- Lower bound on the modulus of `1 + exp W` when `W` has real part `-2 sinh a cos b`
and imaginary part `-2 cosh a sin b` with `a ≤ 0` and `cos b ≥ √2 / 2`. -/
private lemma half_exp_le_norm_one_add_exp {W : ℂ} {a b : ℝ} (ha : a ≤ 0)
    (hb : Real.sqrt 2 / 2 ≤ Real.cos b)
    (hWre : W.re = -2 * Real.sinh a * Real.cos b)
    (hWim : W.im = -2 * Real.cosh a * Real.sin b) :
    Real.exp (-(Real.sqrt 2 * Real.sinh a)) / 2 ≤ ‖1 + Complex.exp W‖ := by
  have hsinh : Real.sinh a ≤ 0 := Real.sinh_nonpos_iff.mpr ha
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = -(Real.sqrt 2 * Real.sinh a) := ⟨_, rfl⟩
  rw [← hR]
  have hR0 : 0 ≤ R := by
    have := mul_nonneg hsqrt2_nonneg (neg_nonneg.mpr hsinh)
    rw [hR]; nlinarith [this]
  -- the real part of W dominates R
  have hxR : R ≤ W.re := by
    have h1 : 0 ≤ -2 * Real.sinh a := by linarith
    have h2 : 0 ≤ Real.cos b - Real.sqrt 2 / 2 := by linarith
    have key : W.re - R = (-2 * Real.sinh a) * (Real.cos b - Real.sqrt 2 / 2) := by
      rw [hWre, hR]; ring
    nlinarith [mul_nonneg h1 h2]
  have hp1 : 1 ≤ Real.exp R := Real.one_le_exp hR0
  have hpu : Real.exp R ≤ Real.exp W.re := Real.exp_le_exp.mpr hxR
  have hu0 : 0 ≤ Real.exp W.re := (Real.exp_pos _).le
  have hu1 : 1 ≤ Real.exp W.re := le_trans hp1 hpu
  -- the modulus of 1 + exp W
  have hnorm_sq : ‖1 + Complex.exp W‖ ^ 2 =
      (1 + Real.exp W.re * Real.cos W.im) ^ 2 + (Real.exp W.re * Real.sin W.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.exp_re, Complex.exp_im]
    ring
  have htri : Real.exp W.re ≤ ‖1 + Complex.exp W‖ + 1 := by
    have h := norm_sub_le (1 + Complex.exp W) 1
    have e : 1 + Complex.exp W - 1 = Complex.exp W := by ring
    rw [e, norm_one, Complex.norm_exp] at h
    exact h
  rcases le_or_gt 2 (Real.exp R) with hA | hB
  · linarith
  · have hR1 : R < 1 := by
      by_contra hcon
      have hcon' : 1 ≤ R := not_lt.mp hcon
      have h1 : Real.exp 1 ≤ Real.exp R := Real.exp_le_exp.mpr hcon'
      have h2 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
      linarith
    have hR2 : R ^ 2 = 2 * Real.sinh a ^ 2 := by
      rw [hR, neg_sq, mul_pow, hsqrt2]
    have hsa2 : Real.sinh a ^ 2 ≤ 1 / 2 := by
      nlinarith [mul_nonneg hR0 (sub_nonneg.mpr hR1.le)]
    have hcosh2 : Real.cosh a ^ 2 ≤ 3 / 2 := by
      rw [Real.cosh_sq]; linarith
    have hc2 : 1 / 2 ≤ Real.cos b ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb)
        (by linarith : (0 : ℝ) ≤ Real.cos b + Real.sqrt 2 / 2)]
    have hsb2 : Real.sin b ^ 2 ≤ 1 / 2 := by
      have := Real.sin_sq_add_cos_sq b
      linarith
    have hy2 : W.im ^ 2 ≤ 3 := by
      rw [hWim]
      have e : (-2 * Real.cosh a * Real.sin b) ^ 2 =
          4 * (Real.cosh a ^ 2 * Real.sin b ^ 2) := by ring
      rw [e]
      have := mul_le_mul hcosh2 hsb2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith
    have hcos_y : -1 / 2 ≤ Real.cos W.im := by
      -- `cos y = 2 cos² (y/2) - 1` and `cos (y/2) ≥ 1/2` since `(y/2)² ≤ 3/4`
      have ht2 : (W.im / 2) ^ 2 ≤ 3 / 4 := by nlinarith [hy2]
      have ht1 : |W.im / 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      have hcb := Real.cos_bound ht1
      have e4 : |W.im / 2| ^ 4 = ((W.im / 2) ^ 2) ^ 2 := by
        rw [← sq_abs (W.im / 2)]; ring
      have h4 : |W.im / 2| ^ 4 ≤ 9 / 16 := by
        rw [e4]; nlinarith [sq_nonneg (W.im / 2)]
      have h5 : |W.im / 2| ^ 4 * (5 / 96) ≤ 9 / 16 * (5 / 96) :=
        mul_le_mul_of_nonneg_right h4 (by norm_num)
      have hlb := (abs_le.mp hcb).1
      have hc : 1 / 2 ≤ Real.cos (W.im / 2) := by linarith
      have hdouble : Real.cos W.im = 2 * Real.cos (W.im / 2) ^ 2 - 1 := by
        have h := Real.cos_two_mul (W.im / 2)
        rw [show 2 * (W.im / 2) = W.im by ring] at h
        exact h
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc)]
    have hsq : ‖1 + Complex.exp W‖ ^ 2 =
        1 + 2 * Real.exp W.re * Real.cos W.im + Real.exp W.re ^ 2 := by
      rw [hnorm_sq]
      linear_combination (Real.exp W.re ^ 2) * Real.sin_sq_add_cos_sq W.im
    have hsq1 : 1 ≤ ‖1 + Complex.exp W‖ ^ 2 := by
      rw [hsq]
      have h1 := mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ Real.cos W.im + 1 / 2)
      have h2 := mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ Real.exp W.re - 1)
      linarith
    have hge1 : 1 ≤ ‖1 + Complex.exp W‖ := by
      have hn := norm_nonneg (1 + Complex.exp W)
      by_contra hlt
      have hlt' : ‖1 + Complex.exp W‖ < 1 := not_le.mp hlt
      have h3 := mul_self_lt_mul_self hn hlt'
      have h4 : ‖1 + Complex.exp W‖ ^ 2 = ‖1 + Complex.exp W‖ * ‖1 + Complex.exp W‖ := sq _
      linarith
    linarith

/- Proof sketch. With `v = a + ib`, `a ≤ 0`, `|b| ≤ π/4`, `w = -2 sinh v`: `analyticStepC v = exp (-w) / (exp (-w) + 1)`, `‖exp (-w)‖ = exp (2 sinh a cos b) ≤ exp (√2 sinh a) ≤ 1` (`sinh a ≤ 0`, `cos b ≥ 1/√2`), and `‖exp (-w) + 1‖ ≥ 1/2` exactly as in the case `a ≥ 0` of `norm_analyticStepC_le` (Pending/AnalyticStepBound.lean) applied to `-w`. Hence `‖analyticStepC v‖ ≤ 2 exp (√2 sinh a)`. -/
/-- For nonpositive real part the holomorphic step is at most `2 exp (√2 sinh (Re v))` on the strip `|Im v| ≤ π/4`. -/
theorem norm_analyticStepC_le_of_re_nonpos {v : ℂ} (hv : |v.im| ≤ Real.pi / 4) (hre : v.re ≤ 0) :
    ‖analyticStepC v‖ ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh v.re) := by
  obtain ⟨hWre, hWim⟩ := re_im_neg_two_mul_sinh v
  have hlow := half_exp_le_norm_one_add_exp hre
    (sqrt_two_div_two_le_cos_of_abs_le hv) hWre hWim
  unfold analyticStepC
  rw [norm_div, norm_one, one_div]
  calc ‖1 + Complex.exp (-2 * Complex.sinh v)‖⁻¹
      ≤ (Real.exp (-(Real.sqrt 2 * Real.sinh v.re)) / 2)⁻¹ :=
        inv_anti₀ (by positivity) hlow
    _ = 2 * Real.exp (Real.sqrt 2 * Real.sinh v.re) := by
        rw [Real.exp_neg, inv_div, div_inv_eq_mul]

end Hilbert16.OneRateLayers
