import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.Pending.AnalyticStepBound
import Hilbert16.OneRateLayers.Pending.AnalyticStepDecay
import Hilbert16.OneRateLayers.Pending.SoftChargeSum
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Soft inverse-clock truncations are close to sharp ones

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-! ### Elementary bounds for the complex step -/

private lemma complex_sinh_re (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have h : Complex.sinh z = ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast
    ring
  rw [h]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero]

private lemma complex_sinh_im (z : ℂ) :
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have h : Complex.sinh z = ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast
    ring
  rw [h]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

private lemma exp_neg_two_sinh_re (u : ℂ) :
    (-2 * Complex.sinh u).re = -2 * (Real.sinh u.re * Real.cos u.im) := by
  simp [Complex.mul_re, complex_sinh_re]

private lemma exp_neg_two_sinh_im (u : ℂ) :
    (-2 * Complex.sinh u).im = -2 * (Real.cosh u.re * Real.sin u.im) := by
  simp [Complex.mul_im, complex_sinh_im]

private lemma cos_ge_sqrt_two_div_two {b : ℝ} (hb : |b| ≤ Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ Real.cos b := by
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos |b| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg b) (by linarith [Real.pi_pos]) hb
  rwa [Real.cos_abs, Real.cos_pi_div_four] at h1

private lemma cos_pos_of_abs_le_pi_div_four {b : ℝ} (hb : |b| ≤ Real.pi / 4) :
    0 < Real.cos b :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [neg_abs_le b, Real.pi_pos], by linarith [le_abs_self b, Real.pi_pos]⟩

private lemma sin_sq_le_half {b : ℝ} (hb : |b| ≤ Real.pi / 4) : Real.sin b ^ 2 ≤ 1 / 2 := by
  have hc := cos_ge_sqrt_two_div_two hb
  have hc0 : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
  have h2 : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos b ^ 2 := pow_le_pow_left₀ hc0 hc 2
  have h3 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have := Real.sin_sq_add_cos_sq b
  nlinarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr h2e

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

/-- On the strip `|Im u| ≤ π/4` and `Re u ≥ 0` the denominator `1 + exp (-2 sinh u)`
of the step is bounded below by `1/2`. -/
private lemma norm_one_add_exp_neg_two_sinh_ge_half {u : ℂ}
    (him : |u.im| ≤ Real.pi / 4) (hre : 0 ≤ u.re) :
    (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + Complex.exp (-2 * Complex.sinh u)‖ := by
  set w : ℂ := -2 * Complex.sinh u with hw
  set E : ℂ := Complex.exp w with hE
  have hEre : E.re = Real.exp w.re * Real.cos w.im := by
    rw [hE, Complex.exp_re]
  have hEnorm : ‖E‖ = Real.exp w.re := by
    rw [hE, Complex.norm_exp]
  have hwre : w.re = -2 * (Real.sinh u.re * Real.cos u.im) := exp_neg_two_sinh_re u
  have hwim : w.im = -2 * (Real.cosh u.re * Real.sin u.im) := exp_neg_two_sinh_im u
  have hcos_pos : 0 < Real.cos u.im := cos_pos_of_abs_le_pi_div_four him
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos u.im := cos_ge_sqrt_two_div_two him
  have hsinh_nonneg : 0 ≤ Real.sinh u.re := Real.sinh_nonneg_iff.mpr hre
  have hexp_le_one : Real.exp w.re ≤ 1 := by
    rw [hwre, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hsinh_nonneg hcos_pos.le]
  by_cases hsmall : ‖E‖ ≤ 1 / 2
  · have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + E‖ + ‖E‖ := by
      have h := norm_add_le ((1 : ℂ) + E) (-E)
      have h' : ((1 : ℂ) + E) + (-E) = 1 := by ring
      rw [h', norm_neg, norm_one] at h
      exact h
    linarith
  · have hbig : (1 / 2 : ℝ) < ‖E‖ := lt_of_not_ge hsmall
    have hlogBound : 2 * Real.sinh u.re * Real.cos u.im ≤ Real.log 2 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp w.re := by
        rw [← hEnorm]
        exact le_of_lt hbig
      rw [hwre] at hhalf
      have hlog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [← hlog] at hhalf
      rw [Real.exp_le_exp] at hhalf
      linarith
    have hsinh_le : Real.sinh u.re ≤ Real.log 2 / Real.sqrt 2 := by
      have hmul : Real.sinh u.re * (Real.sqrt 2 / 2) ≤ Real.sinh u.re * Real.cos u.im :=
        mul_le_mul_of_nonneg_left hcos_ge hsinh_nonneg
      have h2 : Real.sqrt 2 * Real.sinh u.re ≤ Real.log 2 := by
        nlinarith [hlogBound, hmul]
      rw [le_div_iff₀ sqrt_two_pos]
      linarith
    have ha_le : u.re ≤ Real.log 2 / Real.sqrt 2 :=
      (Real.self_le_sinh_iff.mpr hre).trans hsinh_le
    have hsinh_sq : Real.sinh u.re ^ 2 ≤ 1 / 2 := by
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hlog_sq : Real.log 2 ^ 2 < 1 := by
        have h1 : 0 < 1 - Real.log 2 := by linarith [log_two_lt_one]
        have h2 : 0 < 1 + Real.log 2 := by linarith [hlog2pos]
        have h3 : 0 < (1 - Real.log 2) * (1 + Real.log 2) := mul_pos h1 h2
        nlinarith
      have hsq : (Real.log 2 / Real.sqrt 2) ^ 2 < 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith
      calc Real.sinh u.re ^ 2 ≤ (Real.log 2 / Real.sqrt 2) ^ 2 :=
            pow_le_pow_left₀ hsinh_nonneg hsinh_le 2
        _ ≤ 1 / 2 := le_of_lt hsq
    have hcosh_sq : Real.cosh u.re ^ 2 ≤ 3 / 2 := by
      rw [Real.cosh_sq]
      linarith
    have hsin_sq : Real.sin u.im ^ 2 ≤ 1 / 2 := sin_sq_le_half him
    have hsin_sq_nonneg : 0 ≤ Real.sin u.im ^ 2 := sq_nonneg _
    have hwim_sq : w.im ^ 2 ≤ 3 := by
      rw [hwim]
      have hprod : Real.cosh u.re ^ 2 * Real.sin u.im ^ 2 ≤ (3 / 2) * (1 / 2) :=
        mul_le_mul hcosh_sq hsin_sq hsin_sq_nonneg (by norm_num)
      nlinarith
    have hcos_im : -(1 / 2 : ℝ) ≤ Real.cos w.im := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := w.im)
      linarith
    have hre_lower : -(1 / 2 : ℝ) ≤ E.re := by
      rw [hEre]
      have hcos_le : -(1 / 2 : ℝ) ≤ Real.cos w.im := hcos_im
      by_cases hc : 0 ≤ Real.cos w.im
      · nlinarith [Real.exp_pos w.re, hexp_le_one]
      · have hstep : Real.exp w.re * Real.cos w.im ≥ 1 * Real.cos w.im :=
          mul_le_mul_of_nonpos_right hexp_le_one (le_of_not_ge hc)
        nlinarith
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + E‖ := by
      have h1 : (1 + E).re ≤ ‖(1 : ℂ) + E‖ := Complex.re_le_norm (1 + E)
      have h2 : (1 + E).re = 1 + E.re := by simp
      linarith
    linarith

private lemma analyticStepC_eq_exp2_div (u : ℂ)
    (h1 : (1 : ℂ) + Complex.exp (Complex.sinh u * 2) ≠ 0) :
    analyticStepC u = Complex.exp (Complex.sinh u * 2) /
      (1 + Complex.exp (Complex.sinh u * 2)) := by
  set E : ℂ := Complex.exp (Complex.sinh u * 2)
  have hE : E ≠ 0 := by
    rw [show E = Complex.exp (Complex.sinh u * 2) from rfl]
    exact Complex.exp_ne_zero _
  have h1E : (1 : ℂ) + E ≠ 0 := h1
  have h1K : (1 : ℂ) + E⁻¹ ≠ 0 := by
    intro h
    apply h1E
    have hm : E * (1 + E⁻¹) = 0 := by rw [h, mul_zero]
    rwa [mul_add, mul_one, mul_inv_cancel₀ hE, add_comm] at hm
  unfold analyticStepC
  rw [show (-2 : ℂ) * Complex.sinh u = -(Complex.sinh u * 2) by ring, Complex.exp_neg]
  change 1 / (1 + E⁻¹) = E / (1 + E)
  rw [div_eq_div_iff h1K h1E]
  field_simp
  ring

private lemma one_sub_analyticStepC_eq (u : ℂ)
    (h1 : (1 : ℂ) + Complex.exp (-(Complex.sinh u * 2)) ≠ 0) :
    1 - analyticStepC u = Complex.exp (-(Complex.sinh u * 2)) /
      (1 + Complex.exp (-(Complex.sinh u * 2))) := by
  unfold analyticStepC
  rw [show (-2 : ℂ) * Complex.sinh u = -(Complex.sinh u * 2) by ring]
  field_simp
  ring

private lemma norm_analyticStepC_le_strip {v : ℂ} (hv : |v.im| ≤ Real.pi / 4) :
    ‖analyticStepC v‖ ≤ 2 := by
  by_cases hre : 0 ≤ v.re
  · have hden := norm_one_add_exp_neg_two_sinh_ge_half (u := v) hv hre
    unfold analyticStepC
    rw [norm_div, norm_one]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden)]
    linarith
  · have hre' : v.re < 0 := lt_of_not_ge hre
    set t : ℂ := Complex.exp (Complex.sinh v * 2)
    have ht_norm : ‖t‖ = Real.exp (2 * (Real.sinh v.re * Real.cos v.im)) := by
      rw [show t = Complex.exp (Complex.sinh v * 2) from rfl, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, complex_sinh_re]
      ring
    have ht : ‖t‖ ≤ 1 := by
      rw [ht_norm, Real.exp_le_one_iff]
      have hs : Real.sinh v.re ≤ 0 := Real.sinh_nonpos_iff.mpr hre'.le
      have hcp := cos_pos_of_abs_le_pi_div_four hv
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hs hcp.le]
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + t‖ := by
      have h := norm_one_add_exp_neg_two_sinh_ge_half (u := -v) (by simpa using hv)
        (by simpa using hre'.le)
      rw [show Complex.exp (-2 * Complex.sinh (-v)) = Complex.exp (Complex.sinh v * 2) by
        rw [Complex.sinh_neg]
        congr 1
        ring] at h
      exact h
    have h1t : (1 : ℂ) + t ≠ 0 := by
      intro h
      rw [h, norm_zero] at hden
      linarith
    have hEq := analyticStepC_eq_exp2_div v h1t
    rw [hEq, norm_div]
    change ‖t‖ / ‖(1 : ℂ) + t‖ ≤ 2
    refine (div_le_div₀ (by norm_num) ht (by norm_num) hden).trans_eq ?_
    norm_num

private lemma norm_analyticStepC_decay_of_re_nonpos {v : ℂ} (hv : |v.im| ≤ Real.pi / 4)
    (hre : v.re ≤ 0) :
    ‖analyticStepC v‖ ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh v.re) := by
  set t : ℂ := Complex.exp (Complex.sinh v * 2)
  have ht_norm : ‖t‖ = Real.exp (2 * (Real.sinh v.re * Real.cos v.im)) := by
    rw [show t = Complex.exp (Complex.sinh v * 2) from rfl, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, complex_sinh_re]
    ring
  have ht_le : ‖t‖ ≤ Real.exp (Real.sqrt 2 * Real.sinh v.re) := by
    rw [ht_norm, Real.exp_le_exp]
    have hs : Real.sinh v.re ≤ 0 := Real.sinh_nonpos_iff.mpr hre
    have hcg : Real.sqrt 2 / 2 ≤ Real.cos v.im := cos_ge_sqrt_two_div_two hv
    nlinarith [mul_le_mul_of_nonpos_left hcg hs]
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + t‖ := by
    have h := norm_one_add_exp_neg_two_sinh_ge_half (u := -v) (by simpa using hv)
      (by simpa using hre)
    rw [show Complex.exp (-2 * Complex.sinh (-v)) = Complex.exp (Complex.sinh v * 2) by
      rw [Complex.sinh_neg]
      congr 1
      ring] at h
    exact h
  have h1t : (1 : ℂ) + t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden
    linarith
  have hEq := analyticStepC_eq_exp2_div v h1t
  rw [hEq, norm_div]
  change ‖t‖ / ‖(1 : ℂ) + t‖ ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh v.re)
  refine (div_le_div₀ (Real.exp_pos _).le ht_le (by norm_num) hden).trans_eq ?_
  ring

private lemma norm_one_sub_analyticStepC_le {u : ℂ} (hu : |u.im| ≤ Real.pi / 4)
    (hre : 0 ≤ u.re) :
    ‖1 - analyticStepC u‖ ≤ 2 * Real.exp (-(Real.sqrt 2 * Real.sinh u.re)) := by
  set E : ℂ := Complex.exp (-(Complex.sinh u * 2))
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + E‖ := by
    have h := norm_one_add_exp_neg_two_sinh_ge_half (u := u) hu hre
    rw [show Complex.exp (-2 * Complex.sinh u) = Complex.exp (-(Complex.sinh u * 2)) by
      congr 1
      ring] at h
    exact h
  have h1E : (1 : ℂ) + E ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden
    linarith
  have hEq := one_sub_analyticStepC_eq u h1E
  have hE_norm : ‖E‖ ≤ Real.exp (-(Real.sqrt 2 * Real.sinh u.re)) := by
    have hEn : ‖E‖ = Real.exp (-2 * (Real.sinh u.re * Real.cos u.im)) := by
      rw [show E = Complex.exp (-(Complex.sinh u * 2)) from rfl, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, complex_sinh_re]
      ring
    rw [hEn, Real.exp_le_exp]
    have hs : 0 ≤ Real.sinh u.re := Real.sinh_nonneg_iff.mpr hre
    have hcg : Real.sqrt 2 / 2 ≤ Real.cos u.im := cos_ge_sqrt_two_div_two hu
    nlinarith [mul_le_mul_of_nonneg_left hcg hs]
  rw [hEq, norm_div]
  change ‖E‖ / ‖(1 : ℂ) + E‖ ≤ 2 * Real.exp (-(Real.sqrt 2 * Real.sinh u.re))
  refine (div_le_div₀ (Real.exp_pos _).le hE_norm (by norm_num) hden).trans_eq ?_
  ring

private lemma sinh_sub_sinh (u v : ℝ) :
    Real.sinh u - Real.sinh v = 2 * Real.cosh ((u + v) / 2) * Real.sinh ((u - v) / 2) := by
  have h1 := Real.sinh_add ((u + v) / 2) ((u - v) / 2)
  have h2 := Real.sinh_sub ((u + v) / 2) ((u - v) / 2)
  have hu : (u + v) / 2 + (u - v) / 2 = u := by ring
  have hv : (u + v) / 2 - (u - v) / 2 = v := by ring
  rw [hu] at h1
  rw [hv] at h2
  linear_combination h1 - h2

private lemma sinh_shift_diff (a d : ℝ) :
    Real.sinh (a - (d + 1)) - Real.sinh (a - d) =
      -(2 * Real.sinh (1 / 2) * Real.cosh (d - a + 1 / 2)) := by
  have h := sinh_sub_sinh (a - (d + 1)) (a - d)
  have hu : ((a - (d + 1)) + (a - d)) / 2 = a - d - 1 / 2 := by ring
  have hv : ((a - (d + 1)) - (a - d)) / 2 = -(1 / 2) := by ring
  rw [hu, hv, Real.sinh_neg] at h
  have harg : a - d - 1 / 2 = -(d - a + 1 / 2) := by ring
  rw [harg, Real.cosh_neg] at h
  linarith

private lemma cosh_ge_sq_div_eight {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 8 ≤ Real.cosh y := by
  have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by
    have := Real.add_one_le_exp (y / 2)
    linarith
  have h2 : (1 + y / 2) ^ 2 ≤ Real.exp y := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + y / 2) h1 2
    rwa [show Real.exp (y / 2) ^ 2 = Real.exp y by
      rw [← Real.exp_nat_mul]
      congr 1
      ring] at h
  have h3 : y ^ 2 / 4 ≤ (1 + y / 2) ^ 2 := by nlinarith [sq_nonneg (y / 2)]
  have h4 : Real.exp y / 2 ≤ Real.cosh y := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-y)
    linarith
  linarith

private lemma far_ratio_core {G p R a : ℝ} (hG : 0 < G) (hp : 0 < p)
    (hpG : 8 * p * G ≤ 1) (hR : 0 < R) (ha1 : 1 ≤ a) (haR : a ≤ 2 * p * R)
    {d : ℕ} (hd : 2 * a ≤ (d : ℝ)) :
    ((d : ℝ) + 1) * (G / R) *
      Real.exp (-(2 * Real.sqrt 2 * Real.sinh (1 / 2) * Real.cosh ((d : ℝ) - a + 1 / 2))) ≤
      3 / 4 := by
  have hGR : G / R ≤ 1 / 4 := by
    have h1 : G / R ≤ 2 * p * G / a := by
      rw [div_le_div_iff₀ hR (by linarith : (0 : ℝ) < a)]
      nlinarith [hG.le, haR]
    have h2 : 2 * p * G / a ≤ 2 * p * G := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < a)]
      nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp) hG, ha1]
    have h3 : 2 * p * G ≤ 1 / 4 := by linarith
    linarith
  set y : ℝ := (d : ℝ) - a + 1 / 2 with hy
  have hy32 : 3 / 2 ≤ y := by
    have : (2 : ℝ) * a ≤ (d : ℝ) := hd
    rw [hy]
    linarith
  have hy0 : 0 ≤ y := by linarith
  have hd1 : (d : ℝ) + 1 ≤ 2 * y := by
    have : (2 : ℝ) * a ≤ (d : ℝ) := hd
    rw [hy]
    linarith
  have hcosh : y ^ 2 / 8 ≤ Real.cosh y := cosh_ge_sq_div_eight hy0
  have hfactor : (1 : ℝ) ≤ 2 * Real.sqrt 2 * Real.sinh (1 / 2) := by
    have hs : (1 / 2 : ℝ) ≤ Real.sinh (1 / 2) := by
      have := Real.self_le_sinh_iff.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith [hs, hsq]
  have hexp_le : Real.exp (-(2 * Real.sqrt 2 * Real.sinh (1 / 2) * Real.cosh y)) ≤
      Real.exp (-(y ^ 2 / 8)) := by
    apply Real.exp_le_exp.mpr
    have hc : 0 ≤ Real.cosh y := (Real.cosh_pos y).le
    nlinarith [hcosh, hfactor, hc, mul_nonneg (sub_nonneg.mpr hfactor) hc]
  have hfinal : 2 * y * Real.exp (-(y ^ 2 / 8)) ≤ 3 := by
    have hexp_pos : 0 < Real.exp (y ^ 2 / 8) := Real.exp_pos _
    have hbase : 1 + y ^ 2 / 8 ≤ Real.exp (y ^ 2 / 8) := by
      have := Real.add_one_le_exp (y ^ 2 / 8)
      linarith
    have h2y : 2 * y ≤ 3 * Real.exp (y ^ 2 / 8) := by
      nlinarith [hbase, sq_nonneg (y - 8 / 3)]
    have hmul : Real.exp (y ^ 2 / 8) * Real.exp (-(y ^ 2 / 8)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc 2 * y * Real.exp (-(y ^ 2 / 8)) = (2 * y) * Real.exp (-(y ^ 2 / 8)) := by ring
      _ ≤ (3 * Real.exp (y ^ 2 / 8)) * Real.exp (-(y ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_right h2y (Real.exp_pos _).le
      _ = 3 * (Real.exp (y ^ 2 / 8) * Real.exp (-(y ^ 2 / 8))) := by ring
      _ = 3 := by rw [hmul]; norm_num
  have hgnonneg : 0 ≤ G / R := by positivity
  have hd1nonneg : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have hy2nonneg : (0 : ℝ) ≤ 2 * y := by linarith
  have hmul : ((d : ℝ) + 1) * (G / R) ≤ (2 * y) * (1 / 4) :=
    mul_le_mul hd1 hGR hgnonneg hy2nonneg
  have hexp_nonneg : 0 ≤ Real.exp (-(2 * Real.sqrt 2 * Real.sinh (1 / 2) * Real.cosh y)) :=
    (Real.exp_pos _).le
  calc ((d : ℝ) + 1) * (G / R) *
        Real.exp (-(2 * Real.sqrt 2 * Real.sinh (1 / 2) * Real.cosh y))
      ≤ ((2 * y) * (1 / 4)) * Real.exp (-(y ^ 2 / 8)) :=
        mul_le_mul hmul hexp_le hexp_nonneg (by positivity)
    _ = (1 / 4) * (2 * y * Real.exp (-(y ^ 2 / 8))) := by ring
    _ ≤ (1 / 4) * 3 := by linarith
    _ = 3 / 4 := by norm_num

private lemma factorial_cast_pos (d : ℕ) : (0 : ℝ) < (d.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos d

private lemma far_ratio_le {G p R a : ℝ} (hG : 0 < G) (hp : 0 < p)
    (hpG : 8 * p * G ≤ 1) (hR : 0 < R) (ha1 : 1 ≤ a) (haR : a ≤ 2 * p * R)
    {d : ℕ} (hd : 2 * a ≤ (d : ℝ)) :
    ((d + 1).factorial : ℝ) * (G / R) ^ (d + 1) *
        Real.exp (Real.sqrt 2 * Real.sinh (a - ((d : ℝ) + 1))) ≤
      (3 / 4) * ((d.factorial : ℝ) * (G / R) ^ d * Real.exp (Real.sqrt 2 * Real.sinh (a - d))) := by
  have hfac : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpow : (G / R) ^ (d + 1) = (G / R) ^ d * (G / R) := pow_succ _ d
  have hexp : Real.exp (Real.sqrt 2 * Real.sinh (a - ((d : ℝ) + 1))) =
      Real.exp (Real.sqrt 2 * Real.sinh (a - d)) *
        Real.exp (-(2 * Real.sqrt 2 * Real.sinh (1 / 2) * Real.cosh ((d : ℝ) - a + 1 / 2))) := by
    rw [← Real.exp_add]
    congr 1
    have h := sinh_shift_diff a (d : ℝ)
    calc Real.sqrt 2 * Real.sinh (a - ((d : ℝ) + 1))
        = Real.sqrt 2 * (Real.sinh (a - (d : ℝ)) +
            -(2 * Real.sinh (1 / 2) * Real.cosh ((d : ℝ) - a + 1 / 2))) := by
          rw [← h]
          ring
      _ = Real.sqrt 2 * Real.sinh (a - (d : ℝ)) +
            -(2 * Real.sqrt 2 * Real.sinh (1 / 2) * Real.cosh ((d : ℝ) - a + 1 / 2)) := by
          ring
  have hcore := far_ratio_core hG hp hpG hR ha1 haR hd
  have hcommon : 0 ≤ (d.factorial : ℝ) * (G / R) ^ d * Real.exp (Real.sqrt 2 * Real.sinh (a - d)) := by
    have := factorial_cast_pos d
    positivity
  calc ((d + 1).factorial : ℝ) * (G / R) ^ (d + 1) *
        Real.exp (Real.sqrt 2 * Real.sinh (a - ((d : ℝ) + 1)))
      = (((d : ℝ) + 1) * (G / R) *
          Real.exp (-(2 * Real.sqrt 2 * Real.sinh (1 / 2) * Real.cosh ((d : ℝ) - a + 1 / 2)))) *
        ((d.factorial : ℝ) * (G / R) ^ d * Real.exp (Real.sqrt 2 * Real.sinh (a - d))) := by
        rw [hfac, hpow, hexp]
        ring
    _ ≤ (3 / 4) * ((d.factorial : ℝ) * (G / R) ^ d * Real.exp (Real.sqrt 2 * Real.sinh (a - d))) :=
        mul_le_mul_of_nonneg_right hcore hcommon

private lemma far_base_le {G p R a : ℝ} (hG : 0 < G) (hp : 0 < p)
    (hpG : 8 * p * G ≤ 1) (hR : 0 < R) (ha1 : 1 ≤ a) (haR : a ≤ 2 * p * R)
    {d : ℕ} (hd : 2 * a ≤ (d : ℝ)) (hdtop : (d : ℝ) < 2 * a + 1) :
    (d.factorial : ℝ) * (G / R) ^ d * Real.exp (Real.sqrt 2 * Real.sinh (a - d)) ≤
      Real.exp (-(Real.sqrt 2 * Real.sinh a)) := by
  have hexp_le : Real.exp (Real.sqrt 2 * Real.sinh (a - d)) ≤
      Real.exp (-(Real.sqrt 2 * Real.sinh a)) := by
    apply Real.exp_le_exp.mpr
    have hle : a - (d : ℝ) ≤ -a := by linarith
    have hsinh : Real.sinh (a - d) ≤ Real.sinh (-a) := Real.sinh_le_sinh.mpr hle
    rw [Real.sinh_neg] at hsinh
    have hm := mul_le_mul_of_nonneg_left hsinh
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).le
    nlinarith
  have hGRa : G / R ≤ 2 * p * G / a := by
    rw [div_le_div_iff₀ hR (by linarith : (0 : ℝ) < a)]
    nlinarith [hG.le, haR]
  have hGR1 : (d : ℝ) * (G / R) ≤ 3 / 4 := by
    have hd2 : (d : ℝ) ≤ 2 * a + 1 := le_of_lt hdtop
    have hstep : (d : ℝ) * (G / R) ≤ (2 * a + 1) * (2 * p * G / a) := by
      exact mul_le_mul hd2 hGRa (by positivity) (by linarith : (0 : ℝ) ≤ 2 * a + 1)
    have hrewrite : (2 * a + 1) * (2 * p * G / a) = 2 * p * G * (2 + 1 / a) := by
      field_simp
    have hinv : 1 / a ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < a)]
      exact ha1
    have hle : 2 * p * G * (2 + 1 / a) ≤ 2 * p * G * 3 := by
      have hpos : 0 ≤ 2 * p * G := by positivity
      nlinarith
    have h3 : 2 * p * G * 3 ≤ 3 / 4 := by linarith
    linarith [hstep, hrewrite, hle, h3]
  have hfact_le : (d.factorial : ℝ) * (G / R) ^ d ≤ 1 := by
    have hfac : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by
      exact_mod_cast Nat.factorial_le_pow d
    have hstep1 : (d.factorial : ℝ) * (G / R) ^ d ≤ (d : ℝ) ^ d * (G / R) ^ d :=
      mul_le_mul_of_nonneg_right hfac (pow_nonneg (by positivity) d)
    have hstep2 : (d : ℝ) ^ d * (G / R) ^ d = ((d : ℝ) * (G / R)) ^ d := by
      rw [mul_pow]
    have hstep3 : ((d : ℝ) * (G / R)) ^ d ≤ 1 :=
      pow_le_one₀ (by positivity) (le_trans hGR1 (by norm_num : (3 / 4 : ℝ) ≤ 1))
    linarith [hstep1, hstep2, hstep3]
  have hexp_nonneg : 0 ≤ Real.exp (-(Real.sqrt 2 * Real.sinh a)) := (Real.exp_pos _).le
  have hbase_nonneg : 0 ≤ (d.factorial : ℝ) * (G / R) ^ d := by positivity
  calc (d.factorial : ℝ) * (G / R) ^ d * Real.exp (Real.sqrt 2 * Real.sinh (a - d))
      ≤ 1 * Real.exp (-(Real.sqrt 2 * Real.sinh a)) :=
        mul_le_mul hfact_le hexp_le (Real.exp_pos _).le (by norm_num)
    _ = Real.exp (-(Real.sqrt 2 * Real.sinh a)) := one_mul _

private lemma norm_analyticStepC_sub_one_le {u : ℂ} (hu : |u.im| ≤ Real.pi / 4)
    (hre : 0 ≤ u.re) :
    ‖analyticStepC u - 1‖ ≤ 2 * Real.exp (-(Real.sqrt 2 * Real.sinh u.re)) := by
  rw [norm_sub_rev]
  exact norm_one_sub_analyticStepC_le hu hre

private lemma coeff_mul_inv_pow_le {q : ℂ} {c : ℕ → ℂ} {G R : ℝ}
    (hR : ‖q‖ = R) (hRpos : 0 < R) (hcoeff : ∀ j, ‖c j‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (j : ℕ) :
    ‖c j * q⁻¹ ^ j‖ ≤ G * (G / R) ^ j * (j.factorial : ℝ) := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hR
    linarith
  have hinv : ‖q⁻¹ ^ j‖ = R⁻¹ ^ j := by
    rw [norm_pow, norm_inv, hR]
  have hGpow : G ^ (j + 1) * R⁻¹ ^ j = G * (G / R) ^ j := by
    rw [div_pow, pow_succ]
    ring
  calc ‖c j * q⁻¹ ^ j‖ ≤ ‖c j‖ * ‖q⁻¹ ^ j‖ := norm_mul_le _ _
    _ ≤ (G ^ (j + 1) * (j.factorial : ℝ)) * R⁻¹ ^ j := by
        rw [hinv]
        exact mul_le_mul_of_nonneg_right (hcoeff j) (pow_nonneg (inv_nonneg.mpr hRpos.le) j)
    _ = G * (G / R) ^ j * (j.factorial : ℝ) := by
        linear_combination (j.factorial : ℝ) * hGpow

private lemma gevrey_mul_inv_pow_le_half {G p R a : ℝ} (hG : 0 < G) (hpG : 8 * p * G ≤ 1)
    (hR : 0 < R) (ha : 0 < a) (haR : a ≤ 2 * p * R) {d : ℕ} (hd : (d : ℝ) ≤ 2 * a) :
    (d.factorial : ℝ) * (G / R) ^ d ≤ (1 / 2) ^ d := by
  have h1 : G / R ≤ 2 * p * G / a := by
    rw [div_le_div_iff₀ hR ha]
    nlinarith [hG.le, haR]
  have h2 : (2 * a) * (G / R) ≤ (2 * a) * (2 * p * G / a) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (2 * a) * (2 * p * G / a) = 4 * p * G := by
    field_simp
    ring
  have h4 : 4 * p * G ≤ 1 / 2 := by linarith
  have hdGR : (d : ℝ) * (G / R) ≤ 1 / 2 := by
    have hd' : (d : ℝ) * (G / R) ≤ (2 * a) * (G / R) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    linarith
  have hfac : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  calc (d.factorial : ℝ) * (G / R) ^ d ≤ (d : ℝ) ^ d * (G / R) ^ d :=
        mul_le_mul_of_nonneg_right hfac (pow_nonneg (by positivity) d)
    _ = ((d : ℝ) * (G / R)) ^ d := by rw [mul_pow]
    _ ≤ (1 / 2) ^ d := pow_le_pow_left₀ (by positivity) hdGR d

private lemma soft_series_diff_bound {G p a R : ℝ} {q v : ℂ} {c : ℕ → ℂ}
    (hG : 0 < G) (hp : 0 < p) (hpG : 8 * p * G ≤ 1) (hR : ‖q‖ = R) (hRpos : 0 < R)
    (hv : |v.im| ≤ Real.pi / 4) (hva : v.re = a) (ha1 : 1 ≤ a) (haR : a ≤ 2 * p * R)
    (hcoeff : ∀ j, ‖c j‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    {J : ℕ} (hJup : (J : ℝ) ≤ a / 2) :
    ‖(∑' j : ℕ, analyticStepC (v - j) * c j * q⁻¹ ^ j) -
        ∑ j ∈ Finset.range J, c j * q⁻¹ ^ j‖ ≤
      16 * G * (Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) + (1 / 2) ^ J +
        Real.exp (-(Real.sqrt 2 * Real.sinh a))) := by
  set f : ℕ → ℂ := fun j => analyticStepC (v - j) * c j * q⁻¹ ^ j with hf
  set d₀ : ℕ := ⌈2 * a⌉₊ with hd₀
  have hd₀_ge : 2 * a ≤ (d₀ : ℝ) := by
    rw [hd₀]; exact Nat.le_ceil _
  have hd₀_lt : (d₀ : ℝ) < 2 * a + 1 := by
    rw [hd₀]; exact Nat.ceil_lt_add_one (by linarith)
  have hJd₀ : J ≤ d₀ := by
    have hJre : (J : ℝ) ≤ (d₀ : ℝ) := by
      calc (J : ℝ) ≤ a / 2 := hJup
        _ ≤ 2 * a := by linarith
        _ ≤ (d₀ : ℝ) := hd₀_ge
    exact_mod_cast hJre
  set T : ℕ → ℝ := fun d => (d.factorial : ℝ) * (G / R) ^ d *
    Real.exp (Real.sqrt 2 * Real.sinh (a - d)) with hT
  have hTnonneg : ∀ d, 0 ≤ T d := by
    intro d
    rw [hT]
    positivity
  have hratio : ∀ d : ℕ, 2 * a ≤ (d : ℝ) → T (d + 1) ≤ (3 / 4) * T d := by
    intro d hd
    simp only [hT]
    simpa only [Nat.cast_add, Nat.cast_one] using far_ratio_le hG hp hpG hRpos ha1 haR hd
  have hTiter : ∀ n : ℕ, T (d₀ + n) ≤ (3 / 4) ^ n * T d₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep : T (d₀ + n + 1) ≤ (3 / 4) * T (d₀ + n) := by
          apply hratio
          push_cast
          have hn : (0 : ℝ) ≤ n := by positivity
          linarith
        calc T (d₀ + (n + 1)) = T (d₀ + n + 1) := by rw [Nat.add_succ]
          _ ≤ (3 / 4) * T (d₀ + n) := hstep
          _ ≤ (3 / 4) * ((3 / 4) ^ n * T d₀) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (3 / 4) ^ (n + 1) * T d₀ := by ring
  have hfar_norm : ∀ j : ℕ, d₀ ≤ j → ‖f j‖ ≤ 2 * G * T d₀ * (3 / 4) ^ (j - d₀) := by
    intro j hj
    have hj2 : 2 * a ≤ (j : ℝ) := le_trans hd₀_ge (by exact_mod_cast hj)
    have hψ : ‖analyticStepC (v - j)‖ ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (a - j)) := by
      have h := norm_analyticStepC_decay_of_re_nonpos (v := v - (j : ℂ)) (by simpa using hv) (by
        have hre : (v - (j : ℂ)).re = a - (j : ℝ) := by simp [hva]
        rw [hre]
        linarith)
      rwa [show (v - (j : ℂ)).re = a - (j : ℝ) by simp [hva]] at h
    have hcoef := coeff_mul_inv_pow_le hR hRpos hcoeff j
    have hTeq : T j = (j.factorial : ℝ) * (G / R) ^ j *
        Real.exp (Real.sqrt 2 * Real.sinh (a - j)) := by simp only [hT]
    have hiter : T j ≤ (3 / 4) ^ (j - d₀) * T d₀ := by
      have h := hTiter (j - d₀)
      rwa [Nat.add_sub_cancel' hj] at h
    calc ‖f j‖ = ‖analyticStepC (v - j) * c j * q⁻¹ ^ j‖ := by rw [hf]
      _ ≤ ‖analyticStepC (v - j)‖ * ‖c j * q⁻¹ ^ j‖ := by
          rw [mul_assoc]
          exact norm_mul_le _ _
      _ ≤ (2 * Real.exp (Real.sqrt 2 * Real.sinh (a - j))) *
            (G * (G / R) ^ j * (j.factorial : ℝ)) :=
          mul_le_mul hψ hcoef (norm_nonneg _) (by positivity)
      _ = 2 * G * T j := by rw [hTeq]; ring
      _ ≤ 2 * G * (T d₀ * (3 / 4) ^ (j - d₀)) := by
          have hG2 : 0 ≤ 2 * G := by positivity
          nlinarith [hiter, hTnonneg d₀]
      _ = 2 * G * T d₀ * (3 / 4) ^ (j - d₀) := by ring
  have hgeom : Summable (fun j : ℕ => 2 * G * T d₀ * (4 / 3) ^ d₀ * (3 / 4) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left _
  have hev : ∀ᶠ j : ℕ in Filter.atTop, ‖f j‖ ≤ 2 * G * T d₀ * (4 / 3) ^ d₀ * (3 / 4) ^ j := by
    rw [Filter.eventually_atTop]
    refine ⟨d₀, fun j hj => ?_⟩
    refine (hfar_norm j hj).trans ?_
    have hpow : (3 / 4 : ℝ) ^ (j - d₀) = (3 / 4) ^ j * (4 / 3) ^ d₀ := by
      rw [pow_sub₀ (3 / 4 : ℝ) (by norm_num) hj, ← inv_pow]
      congr 1
      norm_num
    rw [hpow]
    exact le_of_eq (by ring)
  have hsumf : Summable f := Summable.of_norm_bounded_eventually_nat hgeom hev
  have hdecomp : (∑' j : ℕ, f j) - ∑ j ∈ Finset.range J, c j * q⁻¹ ^ j =
      (∑ j ∈ Finset.range J, (f j - c j * q⁻¹ ^ j)) + ∑' n : ℕ, f (n + J) := by
    rw [← hsumf.sum_add_tsum_nat_add J, Finset.sum_sub_distrib]
    abel
  have hfirst : ‖∑ j ∈ Finset.range J, (f j - c j * q⁻¹ ^ j)‖ ≤
      4 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) := by
    have hterm : ∀ j ∈ Finset.range J, ‖f j - c j * q⁻¹ ^ j‖ ≤
        2 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) * (1 / 2) ^ j := by
      intro j hj
      have hjJ : j < J := Finset.mem_range.mp hj
      have hj_a : (j : ℝ) < a / 2 := by
        have : (j : ℝ) < (J : ℝ) := by exact_mod_cast hjJ
        linarith
      have hjre : 0 ≤ (v - j).re := by
        have hre : (v - j).re = a - (j : ℝ) := by simp [hva]
        rw [hre]
        linarith
      have hψ := norm_analyticStepC_sub_one_le (u := v - j) (by simpa using hv) hjre
      rw [show (v - (j : ℂ)).re = a - (j : ℝ) by simp [hva]] at hψ
      have hψ' : ‖analyticStepC (v - j) - 1‖ ≤
          2 * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) := by
        refine hψ.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hle : a / 2 ≤ a - (j : ℝ) := by linarith
        have hsinh := Real.sinh_le_sinh.mpr hle
        have hmul := mul_le_mul_of_nonneg_left hsinh
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).le
        linarith [hmul]
      have hjmid : (j : ℝ) ≤ 2 * a := by linarith
      have hcoef := coeff_mul_inv_pow_le hR hRpos hcoeff j
      have hcoef' : ‖c j * q⁻¹ ^ j‖ ≤ G * (1 / 2) ^ j := by
        refine hcoef.trans ?_
        have := gevrey_mul_inv_pow_le_half hG hpG hRpos (by linarith : 0 < a) haR hjmid
        nlinarith
      have hfj : f j - c j * q⁻¹ ^ j = (analyticStepC (v - j) - 1) * (c j * q⁻¹ ^ j) := by
        rw [hf]
        ring
      rw [hfj, norm_mul]
      calc ‖analyticStepC (v - j) - 1‖ * ‖c j * q⁻¹ ^ j‖
          ≤ (2 * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2)))) * (G * (1 / 2) ^ j) :=
            mul_le_mul hψ' hcoef' (norm_nonneg _) (by positivity)
        _ = 2 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) * (1 / 2) ^ j := by ring
    calc ‖∑ j ∈ Finset.range J, (f j - c j * q⁻¹ ^ j)‖
        ≤ ∑ j ∈ Finset.range J, ‖f j - c j * q⁻¹ ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J,
            2 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) * (1 / 2) ^ j :=
          Finset.sum_le_sum hterm
      _ = 2 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) *
            ∑ j ∈ Finset.range J, (1 / 2) ^ j := by rw [Finset.mul_sum]
      _ ≤ 2 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) * 2 := by
          have hsumle : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
            have hconv : (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) =
                ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹ := by
              apply Finset.sum_congr rfl
              intro i _
              rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
            rw [hconv]
            have hts : (∑' x : ℕ, ((2 : ℝ) ^ x)⁻¹) = 2 := by
              simpa [inv_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num] using tsum_geometric_two
            have hsummable : Summable (fun x : ℕ => ((2 : ℝ) ^ x)⁻¹) := by
              simpa [inv_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num] using summable_geometric_two
            have hle := hsummable.sum_le_tsum (Finset.range J) (fun i _ => by positivity)
            rwa [hts] at hle
          have hC : 0 ≤ 2 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) := by positivity
          nlinarith
      _ = 4 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) := by ring
  have hsum_shift : Summable (fun n : ℕ => f (n + J)) := (summable_nat_add_iff J).2 hsumf
  have hmiddle : ‖∑ n ∈ Finset.range (d₀ - J), f (n + J)‖ ≤ 4 * G * (1 / 2) ^ J := by
    have hterm : ∀ n ∈ Finset.range (d₀ - J), ‖f (n + J)‖ ≤
        2 * G * (1 / 2) ^ J * (1 / 2) ^ n := by
      intro n hn
      have hnd : n < d₀ - J := Finset.mem_range.mp hn
      have hdJ : n + J < d₀ := by omega
      have hmid : ((n + J : ℕ) : ℝ) ≤ 2 * a := by
        have hlt : ((n + J : ℕ) : ℝ) < (d₀ : ℝ) := by exact_mod_cast hdJ
        have hlt' : ((n + J : ℕ) : ℝ) < 2 * a := by
          have := Nat.lt_ceil.mp (show n + J < ⌈2 * a⌉₊ by rw [← hd₀]; exact hdJ)
          exact this
        linarith
      have hψ : ‖analyticStepC (v - (n + J))‖ ≤ 2 :=
        norm_analyticStepC_le_strip (by simpa using hv)
      have hcoef := coeff_mul_inv_pow_le hR hRpos hcoeff (n + J)
      have hcoef' : ‖c (n + J) * q⁻¹ ^ (n + J)‖ ≤ G * (1 / 2) ^ (n + J) := by
        refine hcoef.trans ?_
        have := gevrey_mul_inv_pow_le_half hG hpG hRpos (by linarith : 0 < a) haR hmid
        nlinarith
      calc ‖f (n + J)‖ = ‖analyticStepC (v - (n + J)) * c (n + J) * q⁻¹ ^ (n + J)‖ := by
            rw [hf]
            push_cast
            ring
        _ ≤ ‖analyticStepC (v - (n + J))‖ * ‖c (n + J) * q⁻¹ ^ (n + J)‖ := by
            rw [mul_assoc]
            exact norm_mul_le _ _
        _ ≤ 2 * (G * (1 / 2) ^ (n + J)) := mul_le_mul hψ hcoef' (norm_nonneg _) (by norm_num)
        _ = 2 * G * (1 / 2) ^ J * (1 / 2) ^ n := by rw [pow_add]; ring
    calc ‖∑ n ∈ Finset.range (d₀ - J), f (n + J)‖
        ≤ ∑ n ∈ Finset.range (d₀ - J), ‖f (n + J)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (d₀ - J), 2 * G * (1 / 2) ^ J * (1 / 2) ^ n :=
          Finset.sum_le_sum hterm
      _ = 2 * G * (1 / 2) ^ J * ∑ n ∈ Finset.range (d₀ - J), (1 / 2) ^ n := by
          rw [Finset.mul_sum]
      _ ≤ 2 * G * (1 / 2) ^ J * 2 := by
          have hsumle : ∑ n ∈ Finset.range (d₀ - J), (1 / 2 : ℝ) ^ n ≤ 2 := by
            have hconv : (∑ n ∈ Finset.range (d₀ - J), (1 / 2 : ℝ) ^ n) =
                ∑ n ∈ Finset.range (d₀ - J), ((2 : ℝ) ^ n)⁻¹ := by
              apply Finset.sum_congr rfl
              intro i _
              rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
            rw [hconv]
            have hts : (∑' x : ℕ, ((2 : ℝ) ^ x)⁻¹) = 2 := by
              simpa [inv_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num] using tsum_geometric_two
            have hsummable : Summable (fun x : ℕ => ((2 : ℝ) ^ x)⁻¹) := by
              simpa [inv_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num] using summable_geometric_two
            have hle := hsummable.sum_le_tsum (Finset.range (d₀ - J)) (fun i _ => by positivity)
            rwa [hts] at hle
          have hC : 0 ≤ 2 * G * (1 / 2) ^ J := by positivity
          nlinarith
      _ = 4 * G * (1 / 2) ^ J := by ring
  have hfar : ‖∑' n : ℕ, f (n + d₀)‖ ≤
      8 * G * Real.exp (-(Real.sqrt 2 * Real.sinh a)) := by
    have hsum_far : Summable (fun n : ℕ => f (n + d₀)) := (summable_nat_add_iff d₀).2 hsumf
    have hbase := far_base_le (G := G) (p := p) (R := R) (a := a) hG hp hpG hRpos ha1 haR
      hd₀_ge hd₀_lt
    have hTle : T d₀ ≤ Real.exp (-(Real.sqrt 2 * Real.sinh a)) := by
      simp only [hT]
      exact hbase
    have hterm : ∀ n : ℕ, ‖f (n + d₀)‖ ≤ 2 * G * T d₀ * (3 / 4) ^ n := by
      intro n
      have h := hfar_norm (n + d₀) (Nat.le_add_left d₀ n)
      rwa [show n + d₀ - d₀ = n by omega] at h
    have hnorm : ∑' n : ℕ, ‖f (n + d₀)‖ ≤
        8 * G * Real.exp (-(Real.sqrt 2 * Real.sinh a)) := by
      calc ∑' n : ℕ, ‖f (n + d₀)‖ ≤ ∑' n : ℕ, 2 * G * T d₀ * (3 / 4) ^ n := by
            have hgeom' : Summable (fun n : ℕ => 2 * G * T d₀ * (3 / 4) ^ n) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left _
            exact hsum_far.norm.tsum_le_tsum hterm hgeom'
        _ = 2 * G * T d₀ * (∑' n : ℕ, (3 / 4) ^ n) := by rw [tsum_mul_left]
        _ = 2 * G * T d₀ * (1 - 3 / 4)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)]
        _ = 2 * G * T d₀ * 4 := by norm_num
        _ ≤ 2 * G * Real.exp (-(Real.sqrt 2 * Real.sinh a)) * 4 := by
            have hG2 : 0 ≤ 2 * G := by positivity
            nlinarith [hTle]
        _ = 8 * G * Real.exp (-(Real.sqrt 2 * Real.sinh a)) := by ring
    calc ‖∑' n : ℕ, f (n + d₀)‖ ≤ ∑' n : ℕ, ‖f (n + d₀)‖ :=
          norm_tsum_le_tsum_norm hsum_far.norm
      _ ≤ 8 * G * Real.exp (-(Real.sqrt 2 * Real.sinh a)) := hnorm
  have hshift_eq : (∑' n : ℕ, f (n + J)) =
      (∑ n ∈ Finset.range (d₀ - J), f (n + J)) + ∑' n : ℕ, f (n + d₀) := by
    rw [← hsum_shift.sum_add_tsum_nat_add (d₀ - J)]
    congr 1
    apply tsum_congr
    intro n
    congr 1
    omega
  have hsecond : ‖∑' n : ℕ, f (n + J)‖ ≤
      4 * G * (1 / 2) ^ J + 8 * G * Real.exp (-(Real.sqrt 2 * Real.sinh a)) := by
    rw [hshift_eq]
    exact (norm_add_le _ _).trans (add_le_add hmiddle hfar)
  rw [hdecomp]
  calc ‖(∑ j ∈ Finset.range J, (f j - c j * q⁻¹ ^ j)) + ∑' n : ℕ, f (n + J)‖
      ≤ ‖∑ j ∈ Finset.range J, (f j - c j * q⁻¹ ^ j)‖ + ‖∑' n : ℕ, f (n + J)‖ :=
        norm_add_le _ _
    _ ≤ 4 * G * Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) +
          (4 * G * (1 / 2) ^ J + 8 * G * Real.exp (-(Real.sqrt 2 * Real.sinh a))) :=
        add_le_add hfirst hsecond
    _ ≤ 16 * G * (Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) + (1 / 2) ^ J +
          Real.exp (-(Real.sqrt 2 * Real.sinh a))) := by
        have hG0 : 0 ≤ G := hG.le
        have h1 : 0 ≤ Real.exp (-(Real.sqrt 2 * Real.sinh (a / 2))) := (Real.exp_pos _).le
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
        have h3 : 0 ≤ Real.exp (-(Real.sqrt 2 * Real.sinh a)) := (Real.exp_pos _).le
        nlinarith

private lemma eventually_pow_le_exp (k : ℕ) :
    ∃ X : ℝ, ∀ x ≥ X, x ^ k ≤ Real.exp x := by
  have h := (Real.isLittleO_pow_exp_atTop (n := k)).bound (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at h
  obtain ⟨X, hX⟩ := h
  refine ⟨max X 0, fun x hx => ?_⟩
  have hx' : X ≤ x := le_trans (le_max_left _ _) hx
  have h0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hX x hx'
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k),
    abs_of_pos (Real.exp_pos x), one_mul] at h1

private lemma exists_poly_one_add_pow_le_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, (1 + R) ^ k ≤ Real.exp (c * R) := by
  obtain ⟨X, hX⟩ := eventually_pow_le_exp k
  set K : ℝ := (2 : ℝ) ^ k * (2 / c) ^ k with hK
  have hKpos : 0 < K := by
    rw [hK]
    positivity
  refine ⟨max 1 (max (2 * X / c) (2 * Real.log K / c)), le_max_left _ _, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRX : 2 * X / c ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hRK : 2 * Real.log K / c ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hxX : X ≤ c * R / 2 := by
    rw [div_le_iff₀ hc] at hRX
    linarith
  have hk := hX (c * R / 2) hxX
  have hlogK : Real.log K ≤ c * R / 2 := by
    rw [div_le_iff₀ hc] at hRK
    linarith
  have hKle : K ≤ Real.exp (c * R / 2) := (Real.log_le_iff_le_exp hKpos).mp hlogK
  have hRsplit : (2 : ℝ) * R = (4 / c) * (c * R / 2) := by
    field_simp
    ring
  have hK4 : K = (4 / c) ^ k := by
    rw [hK, ← mul_pow]
    congr 1
    ring
  have h2R : (1 + R) ^ k ≤ (2 * R) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith : 1 + R ≤ 2 * R) k
  calc (1 + R) ^ k ≤ (2 * R) ^ k := h2R
    _ = K * (c * R / 2) ^ k := by
        rw [hRsplit, mul_pow, hK4]
    _ ≤ Real.exp (c * R / 2) * Real.exp (c * R / 2) :=
        mul_le_mul hKle hk (by positivity) (by positivity)
    _ = Real.exp (c * R) := by
        rw [← Real.exp_add]
        ring_nf

private lemma exists_const_mul_pow_le_exp (k : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, C * (1 + R) ^ k ≤ Real.exp (c * R) := by
  by_cases hC0 : C = 0
  · refine ⟨0, fun R _ => ?_⟩
    rw [hC0, zero_mul]
    positivity
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  obtain ⟨R₁, hR₁ge, hR₁⟩ := exists_poly_one_add_pow_le_exp k (c := c / 2) (by positivity)
  refine ⟨max R₁ (2 * Real.log C / c), fun R hR => ?_⟩
  have hR1 : R₁ ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : 2 * Real.log C / c ≤ R := le_trans (le_max_right _ _) hR
  have h1 : (1 + R) ^ k ≤ Real.exp (c / 2 * R) := hR₁ R hR1
  have hlogC : Real.log C ≤ c / 2 * R := by
    rw [div_le_iff₀ hc] at hR2
    linarith
  have h2 : C ≤ Real.exp (c / 2 * R) := (Real.log_le_iff_le_exp hCpos).mp hlogC
  have hRpos : 0 ≤ (1 + R) ^ k := pow_nonneg (by linarith [hR₁ge, hR1]) k
  calc C * (1 + R) ^ k ≤ Real.exp (c / 2 * R) * Real.exp (c / 2 * R) :=
        mul_le_mul h2 h1 hRpos (by positivity)
    _ = Real.exp (c * R) := by
        rw [← Real.exp_add]
        ring_nf


/- Proof sketch. Write `ψ := analyticStepC`; for each `l ≤ k` (finitely many, `‖q‖^l ≤ (1+‖q‖)^k`) split
`∑'_d ψ(v - d) c_d q^{-d} - ∑_{d<J} c_d q^{-d} = ∑_{d<J} (ψ(v-d) - 1) c_d q^{-d} + ∑'_{d≥J} ψ(v-d) c_d q^{-d}`.
Gevrey: `‖c_d q^{-d}‖ ≤ G (G d / ‖q‖)^d ≤ G (1/2)^d` for `d ≤ 2 Re v ≤ 4 p ‖q‖` and `8 p G ≤ 1`
(`d! ≤ d^d`). First part: `Re (v - d) ≥ Re v / 2 ≥ p ‖q‖ / 4` for `d < J ≤ Re v / 2`, and
`‖ψ(u) - 1‖ = ‖e^{w}/(1+e^{w})‖ ≤ 2 exp (-√2 sinh (Re u))` on `|Im u| ≤ π/4` (as `norm_analyticStepC_le_of_re_nonpos`,
`w = -2 sinh u`, `Re w ≤ -√2 sinh (Re u)`): doubly exponentially small, times `∑ G (1/2)^d`. Second part:
`d ∈ [J, 2 Re v]`: `‖ψ‖ ≤ 2` (`norm_analyticStepC_le`) and `∑_{d ≥ J} G (1/2)^d ≤ 2 G (1/2)^J ≤ 2 G exp (-c_low log 2 ‖q‖)`;
`d > 2 Re v`: `‖ψ(v - d)‖ ≤ 2 exp (√2 sinh (Re v - d)) ≤ 2 exp (-√2 sinh (d/2))` and `d! (G/‖q‖)^d ≤ (G d/‖q‖)^d ≤ (G d)^d`
(`‖q‖ ≥ R₀ ≥ 1`) is beaten by `exp (√2 sinh (d/2))` (as in `gevrey_weighted_sum_bound`); summable, and the sum over
`d > 2 Re v ≥ (8/5) p R₀` is `≤ exp (-‖q‖)` for `R₀` large. Summability of the soft series from the same bounds. -/
/-- For Gevrey-1 coefficients of one charge `k` with constant `G` and `8 p G ≤ 1`, the inverse-clock series weighted
by the analytic step at a complex order `v` with `Re v ∈ [p |q| / 2, 2 p |q|]`, `|Im v| ≤ π/4`, differs from its
sharp truncation at any order `J ∈ [c_low |q|, Re v / 2]` by `O(exp (-c₀ |q|))`. Source: `07-regular.tex:459–476`. -/
theorem softChargeSum_sub_sharp_stable {S : StableSpec} (c : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ)
    (U : Set (StableBoundedPoint S)) {G p : ℝ} (hG : 0 < G) (hp : 0 < p) (hpG : 8 * p * G ≤ 1)
    (hgev : ∀ k l j, ∀ w ∈ U, ‖c k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) (k : ℕ)
    {lower : ℝ} (hlower : 0 < lower) :
    ∃ C₀ c₀ R₀ : ℝ, 0 < c₀ ∧ ∀ (q v : ℂ) (w : StableBoundedPoint S) (J : ℕ), w ∈ U → R₀ ≤ ‖q‖ →
      |v.im| ≤ Real.pi / 4 → 1 / 2 * p * ‖q‖ ≤ v.re → v.re ≤ 2 * p * ‖q‖ →
      lower * ‖q‖ ≤ J → (J : ℝ) ≤ v.re / 2 →
      ‖(∑ l ∈ Finset.range (k + 1), q ^ l *
            ∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
        ∑ l ∈ Finset.range (k + 1), q ^ l * ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ ≤
        C₀ * Real.exp (-(c₀ * ‖q‖)) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set c₀ : ℝ := min (lower * Real.log 2 / 4) (p / 32) with hc₀def
  have hc₀pos : 0 < c₀ := by
    rw [hc₀def]
    exact lt_min (by positivity) (by positivity)
  have hc₀_low : 4 * c₀ ≤ lower * Real.log 2 := by
    have h := min_le_left (lower * Real.log 2 / 4) (p / 32)
    rw [← hc₀def] at h
    linarith
  have hc₀_p : 32 * c₀ ≤ p := by
    have h := min_le_right (lower * Real.log 2 / 4) (p / 32)
    rw [← hc₀def] at h
    linarith
  obtain ⟨Rabs, hRabs⟩ := exists_const_mul_pow_le_exp k (c := c₀)
    (C := 48 * G * (k + 1)) hc₀pos (by positivity)
  refine ⟨1, c₀, max (2 / p) (max Rabs 1), hc₀pos, ?_⟩
  intro q v w J hwU hR0 hIm hlo hhi hJlow hJup
  have hR_ge : max (2 / p) (max Rabs 1) ≤ ‖q‖ := hR0
  have hR1 : 1 ≤ ‖q‖ :=
    le_trans (le_trans (le_max_right Rabs 1) (le_max_right (2 / p) (max Rabs 1))) hR_ge
  have hRp : 2 / p ≤ ‖q‖ := le_trans (le_max_left (2 / p) (max Rabs 1)) hR_ge
  have hRabs_le : Rabs ≤ ‖q‖ :=
    le_trans (le_trans (le_max_left Rabs 1) (le_max_right (2 / p) (max Rabs 1))) hR_ge
  have hRpos : 0 < ‖q‖ := lt_of_lt_of_le zero_lt_one hR1
  have ha1 : 1 ≤ v.re := by
    have h2 : 1 ≤ 1 / 2 * p * ‖q‖ := by
      have hp2 : 0 < p := hp
      have hmul : p * (2 / p) = 2 := by field_simp
      nlinarith [hRp, hp.le]
    linarith
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have he1 : Real.exp (-(Real.sqrt 2 * Real.sinh (v.re / 2))) ≤
      Real.exp (-(2 * c₀ * ‖q‖)) := by
    apply Real.exp_le_exp.mpr
    have hge : 2 * c₀ * ‖q‖ ≤ Real.sqrt 2 * Real.sinh (v.re / 2) := by
      have h2 : 2 * c₀ * ‖q‖ ≤ v.re / 2 := by
        have h4 : 2 * c₀ ≤ p / 4 := by linarith
        nlinarith [hlo, h4, hp.le, hRpos.le]
      have h3 : v.re / 2 ≤ Real.sqrt 2 * Real.sinh (v.re / 2) := by
        have hs : v.re / 2 ≤ Real.sinh (v.re / 2) :=
          Real.self_le_sinh_iff.mpr (by linarith)
        have hnonneg : 0 ≤ Real.sinh (v.re / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
        nlinarith [hs, hsqrt1, hnonneg]
      linarith
    linarith
  have he2 : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(2 * c₀ * ‖q‖)) := by
    have h12 : (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [h12, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hJ' : lower * ‖q‖ ≤ (J : ℝ) := hJlow
    nlinarith [hc₀_low, hJ', hRpos.le, hlog2pos]
  have he3 : Real.exp (-(Real.sqrt 2 * Real.sinh v.re)) ≤
      Real.exp (-(2 * c₀ * ‖q‖)) := by
    apply Real.exp_le_exp.mpr
    have h2 : 2 * c₀ * ‖q‖ ≤ v.re := by
      have h4 : 2 * c₀ ≤ p / 2 := by linarith
      nlinarith [hlo, h4, hp.le, hRpos.le]
    have h3 : v.re ≤ Real.sqrt 2 * Real.sinh v.re := by
      have hs : v.re ≤ Real.sinh v.re := Real.self_le_sinh_iff.mpr (by linarith)
      have hnonneg : 0 ≤ Real.sinh v.re := Real.sinh_nonneg_iff.mpr (by linarith)
      nlinarith [hs, hsqrt1, hnonneg]
    linarith
  have hbracket : Real.exp (-(Real.sqrt 2 * Real.sinh (v.re / 2))) + (1 / 2 : ℝ) ^ J +
      Real.exp (-(Real.sqrt 2 * Real.sinh v.re)) ≤ 3 * Real.exp (-(2 * c₀ * ‖q‖)) := by
    linarith
  have hD : ∀ l ∈ Finset.range (k + 1),
      ‖(∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
        ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ ≤
      16 * G * (Real.exp (-(Real.sqrt 2 * Real.sinh (v.re / 2))) + (1 / 2 : ℝ) ^ J +
        Real.exp (-(Real.sqrt 2 * Real.sinh v.re))) := by
    intro l _
    exact soft_series_diff_bound (a := v.re) (R := ‖q‖) (q := q) (v := v)
      (c := fun j => c k l j w) (J := J) hG hp hpG rfl hRpos hIm rfl ha1 hhi
      (fun j => hgev k l j w hwU) hJup
  have hD' : ∀ l ∈ Finset.range (k + 1),
      ‖(∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
        ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ ≤
      16 * G * (3 * Real.exp (-(2 * c₀ * ‖q‖))) := by
    intro l hl
    refine (hD l hl).trans ?_
    have hG0 : 0 ≤ 16 * G := by positivity
    exact mul_le_mul_of_nonneg_left hbracket hG0
  have hdecomp :
      (∑ l ∈ Finset.range (k + 1), q ^ l *
          ∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
        ∑ l ∈ Finset.range (k + 1), q ^ l *
          ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j =
      ∑ l ∈ Finset.range (k + 1), q ^ l *
        ((∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
          ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  set Cbig : ℝ := 16 * G * (3 * Real.exp (-(2 * c₀ * ‖q‖))) with hCbig
  have hCbig_nonneg : 0 ≤ Cbig := by
    rw [hCbig]
    positivity
  have hpowle : ∀ l ∈ Finset.range (k + 1), ‖q‖ ^ l ≤ (1 + ‖q‖) ^ k := by
    intro l hl
    have hlk : l ≤ k := by
      have := Finset.mem_range.mp hl
      omega
    have h1 : ‖q‖ ^ l ≤ (1 + ‖q‖) ^ l :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) l
    have h2 : (1 + ‖q‖) ^ l ≤ (1 + ‖q‖) ^ k :=
      pow_le_pow_right₀ (by linarith) hlk
    linarith
  rw [hdecomp]
  calc ‖∑ l ∈ Finset.range (k + 1), q ^ l *
        ((∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
          ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j)‖
      ≤ ∑ l ∈ Finset.range (k + 1),
          ‖q ^ l * ((∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
            ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j)‖ := norm_sum_le _ _
    _ = ∑ l ∈ Finset.range (k + 1), ‖q‖ ^ l *
          ‖(∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
            ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ := by
        apply Finset.sum_congr rfl
        intro l _
        rw [norm_mul, norm_pow]
    _ ≤ ∑ l ∈ Finset.range (k + 1), (1 + ‖q‖) ^ k * Cbig := by
        apply Finset.sum_le_sum
        intro l hl
        have h1 : ‖q‖ ^ l * ‖(∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
            ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ ≤
            ‖q‖ ^ l * Cbig :=
          mul_le_mul_of_nonneg_left (hD' l hl) (pow_nonneg (norm_nonneg _) l)
        have h2 : ‖q‖ ^ l * Cbig ≤ (1 + ‖q‖) ^ k * Cbig :=
          mul_le_mul_of_nonneg_right (hpowle l hl) hCbig_nonneg
        linarith
    _ = ((k + 1 : ℕ) : ℝ) * ((1 + ‖q‖) ^ k * Cbig) := by
        rw [Finset.sum_const, Finset.card_range]
        simp
    _ = ((k + 1 : ℕ) : ℝ) * (1 + ‖q‖) ^ k * Cbig := by ring
    _ = ((k + 1 : ℕ) : ℝ) * (1 + ‖q‖) ^ k *
          (48 * G * Real.exp (-(2 * c₀ * ‖q‖))) := by
        rw [hCbig]
        ring
    _ ≤ Real.exp (c₀ * ‖q‖) * Real.exp (-(2 * c₀ * ‖q‖)) := by
        have h := hRabs ‖q‖ hRabs_le
        have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at h
        have heq : 48 * G * ((k + 1 : ℕ) : ℝ) * (1 + ‖q‖) ^ k =
            ((k + 1 : ℕ) : ℝ) * (1 + ‖q‖) ^ k * (48 * G) := by ring
        rw [heq] at h
        calc ((k + 1 : ℕ) : ℝ) * (1 + ‖q‖) ^ k * (48 * G * Real.exp (-(2 * c₀ * ‖q‖)))
            = (((k + 1 : ℕ) : ℝ) * (1 + ‖q‖) ^ k * (48 * G)) *
                Real.exp (-(2 * c₀ * ‖q‖)) := by ring
          _ ≤ Real.exp (c₀ * ‖q‖) * Real.exp (-(2 * c₀ * ‖q‖)) :=
              mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp (-(c₀ * ‖q‖)) := by
        rw [← Real.exp_add]
        ring_nf
    _ = 1 * Real.exp (-(c₀ * ‖q‖)) := by ring


end Hilbert16.OneRateLayers
