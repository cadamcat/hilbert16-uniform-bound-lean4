import Hilbert16.OneRateLayers.AnalyticStep
/-!
# Bounds of the complex step on a strip

On the strip `|Im v| ≤ π/4` the holomorphic step `analyticStepC v = 1 / (1 + exp w)`,
with `w = -2 sinh v`, has modulus at most `2`. This follows from `1/2 ≤ ‖1 + exp w‖`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

/-- `sinh` at `a + i b` for real `a` and `b`. -/
private lemma sinh_add_mul_I_real (a b : ℝ) :
    Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) +
        ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp only [Complex.ofReal_mul, Complex.ofReal_sinh, Complex.ofReal_cosh,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- `sinh v` split into its real and imaginary parts. -/
private lemma sinh_eq_re_im (v : ℂ) :
    Complex.sinh v = ((Real.sinh v.re * Real.cos v.im : ℝ) : ℂ) +
      ((Real.cosh v.re * Real.sin v.im : ℝ) : ℂ) * Complex.I := by
  have h := sinh_add_mul_I_real v.re v.im
  rwa [Complex.re_add_im] at h

private lemma re_neg_two_sinh (v : ℂ) :
    (-2 * Complex.sinh v).re = -2 * (Real.sinh v.re * Real.cos v.im) := by
  rw [sinh_eq_re_im v]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num

private lemma im_neg_two_sinh (v : ℂ) :
    (-2 * Complex.sinh v).im = -2 * (Real.cosh v.re * Real.sin v.im) := by
  rw [sinh_eq_re_im v]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num

/-- Real algebra: with `p = cos b`, `s = sinh a`, `q = sin b`, `C = cosh a` and
`(s p)² ≤ 9/64`, `p² ≥ 1/2`, the square `(C q)²` is at most `41/64`. -/
private lemma sq_cosh_sin_le (s p q C : ℝ) (hu : 1 / 2 ≤ p ^ 2)
    (hsp : (s * p) ^ 2 ≤ 9 / 64) (hpq : q ^ 2 = 1 - p ^ 2) (hC : C ^ 2 = 1 + s ^ 2) :
    (C * q) ^ 2 ≤ 41 / 64 := by
  have hS : s ^ 2 ≤ 9 / 32 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg s)]
  have hB0 : 0 ≤ 1 - p ^ 2 := by linarith [sq_nonneg q]
  have hB1 : 1 - p ^ 2 ≤ 1 / 2 := by linarith
  have hA1 : 1 + s ^ 2 ≤ 41 / 32 := by linarith
  have hprod : (1 + s ^ 2) * (1 - p ^ 2) ≤ 41 / 32 * (1 / 2) :=
    mul_le_mul hA1 hB1 hB0 (by norm_num)
  have hy : (C * q) ^ 2 = (1 + s ^ 2) * (1 - p ^ 2) := by
    rw [mul_pow, hC, hpq]
  rw [hy]
  linarith

/-- For `|b| ≤ π/4` and `1/2 < exp (-2 sinh a cos b) < 3/2`, the cosine of
`-2 cosh a sin b` is at least `-1/3`. -/
private lemma cos_bound_real (a b : ℝ) (hb : |b| ≤ Real.pi / 4)
    (h1 : 1 / 2 < Real.exp (-2 * (Real.sinh a * Real.cos b)))
    (h2 : Real.exp (-2 * (Real.sinh a * Real.cos b)) < 3 / 2) :
    -(1 / 3) ≤ Real.cos (-2 * (Real.cosh a * Real.sin b)) := by
  -- `exp (3/4) ≥ 2`, from `exp (3/8) ≥ 1 + 3/8 + (3/8)²/2`.
  have hE : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := 3 / 8) (by norm_num)
    have hsq : Real.exp (3 / 4) = Real.exp (3 / 8) * Real.exp (3 / 8) := by
      rw [← Real.exp_add]
      norm_num
    have hm := mul_le_mul hq hq (by norm_num) (Real.exp_pos _).le
    have hm2 : (2 : ℝ) ≤ (1 + 3 / 8 + (3 / 8) ^ 2 / 2) * (1 + 3 / 8 + (3 / 8) ^ 2 / 2) := by
      norm_num
    rw [hsq]
    linarith
  -- lower bound `-3/4 < Re w`
  have hx_lo : -(3 / 4) < -2 * (Real.sinh a * Real.cos b) := by
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have h3 : Real.exp (-2 * (Real.sinh a * Real.cos b)) ≤ Real.exp (-(3 / 4)) :=
      Real.exp_le_exp.mpr hcon'
    have h4 : Real.exp (-(3 / 4)) * Real.exp (3 / 4) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h5 : 0 ≤ Real.exp (-(3 / 4)) := (Real.exp_pos _).le
    have h6 : Real.exp (-(3 / 4)) * 2 ≤ Real.exp (-(3 / 4)) * Real.exp (3 / 4) :=
      mul_le_mul_of_nonneg_left hE h5
    linarith
  -- upper bound `Re w < 1/2`
  have hx_hi : -2 * (Real.sinh a * Real.cos b) < 1 / 2 := by
    have := Real.add_one_le_exp (-2 * (Real.sinh a * Real.cos b))
    linarith
  -- `(sinh a cos b)² ≤ 9/64`
  have hsp : (Real.sinh a * Real.cos b) ^ 2 ≤ 9 / 64 := by
    have h7 : Real.sinh a * Real.cos b < 3 / 8 := by linarith
    have h8 : -(1 / 4) < Real.sinh a * Real.cos b := by linarith
    have h9 := mul_pos (sub_pos.2 h7) (show 0 < 3 / 8 + Real.sinh a * Real.cos b by linarith)
    nlinarith
  -- `cos² b ≥ 1/2`, from `cos b ≥ cos (π/4)` and `cos² (π/4) = 1/2`
  have hk : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    have h := Real.cos_two_mul (Real.pi / 4)
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h
    linarith
  have hk0 : 0 ≤ Real.cos (Real.pi / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpk : Real.cos (Real.pi / 4) ≤ Real.cos b := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg b)
      (show Real.pi / 4 ≤ Real.pi by linarith [Real.pi_pos]) hb
    rwa [Real.cos_abs] at h
  have hu : 1 / 2 ≤ Real.cos b ^ 2 := by
    have hmul := mul_le_mul hpk hpk hk0 (le_trans hk0 hpk)
    nlinarith [hmul, hk]
  have hpq : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := Real.sin_sq b
  have hC : Real.cosh a ^ 2 = 1 + Real.sinh a ^ 2 := by
    rw [Real.cosh_sq]
    ring
  have hC2 : (Real.cosh a * Real.sin b) ^ 2 ≤ 41 / 64 :=
    sq_cosh_sin_le (Real.sinh a) (Real.cos b) (Real.sin b) (Real.cosh a) hu hsp hpq hC
  -- `cos (-2 cosh a sin b) = 2 cos² z - 1` with `z = -cosh a sin b`
  have hy : -2 * (Real.cosh a * Real.sin b) = 2 * (-(Real.cosh a * Real.sin b)) := by ring
  rw [hy, Real.cos_two_mul]
  have hz2 : (-(Real.cosh a * Real.sin b)) ^ 2 ≤ 41 / 64 := by
    rw [neg_sq]
    exact hC2
  have hz1 : |-(Real.cosh a * Real.sin b)| ≤ 1 := by
    have hsq := sq_abs (-(Real.cosh a * Real.sin b))
    nlinarith [abs_nonneg (-(Real.cosh a * Real.sin b))]
  have hcb := Real.cos_bound hz1
  have habs4 : |-(Real.cosh a * Real.sin b)| ^ 4 ≤ (41 / 64) ^ 2 := by
    have hsq := sq_abs (-(Real.cosh a * Real.sin b))
    have h0 : |-(Real.cosh a * Real.sin b)| ^ 2 ≤ 41 / 64 := by
      rw [hsq]
      exact hz2
    nlinarith [abs_nonneg (-(Real.cosh a * Real.sin b))]
  have hcz : 3 / 5 ≤ Real.cos (-(Real.cosh a * Real.sin b)) := by
    have := (abs_le.mp hcb).1
    linarith
  nlinarith [hcz]

/-- If `1/2 < exp (Re w) < 3/2` then `cos (Im w) ≥ -1/3`, for `w = -2 sinh v` on the strip. -/
private lemma cos_im_ge_of_mid {v : ℂ} (hv : |v.im| ≤ Real.pi / 4)
    (h1 : 1 / 2 < Real.exp (-2 * Complex.sinh v).re)
    (h2 : Real.exp (-2 * Complex.sinh v).re < 3 / 2) :
    -(1 / 3) ≤ Real.cos (-2 * Complex.sinh v).im := by
  rw [re_neg_two_sinh] at h1 h2
  rw [im_neg_two_sinh]
  exact cos_bound_real v.re v.im hv h1 h2

/-- Lower bound `1/2` for `‖1 + exp w‖`, given `cos (Im w) ≥ -1/3` whenever
`1/2 < exp (Re w) < 3/2`. -/
private lemma half_le_norm_one_add_exp (w : ℂ)
    (hc : 1 / 2 < Real.exp w.re → Real.exp w.re < 3 / 2 → -(1 / 3) ≤ Real.cos w.im) :
    1 / 2 ≤ ‖1 + Complex.exp w‖ := by
  have hnorm : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
  have hpos : 0 < Real.exp w.re := Real.exp_pos _
  have hre : (1 + Complex.exp w).re = 1 + Real.exp w.re * Real.cos w.im := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_re]
  have hreN : (1 + Complex.exp w).re ≤ ‖1 + Complex.exp w‖ := Complex.re_le_norm _
  have hup : ‖Complex.exp w‖ ≤ ‖1 + Complex.exp w‖ + 1 := by
    have h : Complex.exp w = (1 + Complex.exp w) + (-1 : ℂ) := by ring
    calc ‖Complex.exp w‖ = ‖(1 + Complex.exp w) + (-1 : ℂ)‖ := by rw [← h]
      _ ≤ ‖1 + Complex.exp w‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
      _ = ‖1 + Complex.exp w‖ + 1 := by simp
  have hdown : 1 ≤ ‖1 + Complex.exp w‖ + ‖Complex.exp w‖ := by
    have h : (1 : ℂ) = (1 + Complex.exp w) + (-Complex.exp w) := by ring
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖(1 + Complex.exp w) + (-Complex.exp w)‖ := by rw [← h]
      _ ≤ ‖1 + Complex.exp w‖ + ‖-Complex.exp w‖ := norm_add_le _ _
      _ = ‖1 + Complex.exp w‖ + ‖Complex.exp w‖ := by rw [norm_neg]
  rw [hnorm] at hup hdown
  by_cases h1 : Real.exp w.re ≤ 1 / 2
  · linarith
  by_cases h2 : 3 / 2 ≤ Real.exp w.re
  · linarith
  have h1' : 1 / 2 < Real.exp w.re := not_le.mp h1
  have h2' : Real.exp w.re < 3 / 2 := not_le.mp h2
  have hc' := hc h1' h2'
  have hR : 1 / 2 ≤ 1 + Real.exp w.re * Real.cos w.im := by
    nlinarith [mul_nonneg hpos.le (show (0 : ℝ) ≤ Real.cos w.im + 1 / 3 by linarith)]
  linarith

/-- The holomorphic step is bounded by `2` on the strip `|Im v| ≤ π/4`. -/
theorem norm_analyticStepC_le {v : ℂ} (hv : |v.im| ≤ Real.pi / 4) : ‖analyticStepC v‖ ≤ 2 := by
  have hden : 1 / 2 ≤ ‖1 + Complex.exp (-2 * Complex.sinh v)‖ :=
    half_le_norm_one_add_exp _ (fun h1 h2 => cos_im_ge_of_mid hv h1 h2)
  have hpos : 0 < ‖1 + Complex.exp (-2 * Complex.sinh v)‖ := by linarith
  unfold analyticStepC
  rw [norm_div, norm_one, div_le_iff₀ hpos]
  linarith

end Hilbert16.OneRateLayers
