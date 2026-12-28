import Hilbert16.OneRateLayers.AnalyticStep
/-!
# The complex step is holomorphic on a strip
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set

/-- The real part of the complex hyperbolic sine, in terms of the real and imaginary
parts of its argument. -/
private lemma sinh_re (v : ℂ) : (Complex.sinh v).re = Real.sinh v.re * Real.cos v.im := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.cos_ofReal_re]

/-- The imaginary part of the complex hyperbolic sine, in terms of the real and imaginary
parts of its argument. -/
private lemma sinh_im (v : ℂ) : (Complex.sinh v).im = Real.cosh v.re * Real.sin v.im := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.sin_ofReal_re]

/-- `1 + exp (-2 sinh v)` does not vanish on the strip `|Im v| < π/2`. -/
private lemma oneAddExpNegTwoSinhNeZero {v : ℂ} (hv : |v.im| < Real.pi / 2) :
    1 + Complex.exp (-2 * Complex.sinh v) ≠ 0 := by
  intro hzero
  have hexp : Complex.exp (-2 * Complex.sinh v) = -1 := by linear_combination hzero
  obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hv
  have hcos : 0 < Real.cos v.im := Real.cos_pos_of_mem_Ioo ⟨hb₁, hb₂⟩
  have hsin_lt : Real.sin v.im < 1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := v.im) (y := Real.pi / 2)
      (by linarith) le_rfl hb₂
    simpa using h
  have hsin_gt : -1 < Real.sin v.im := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := -(Real.pi / 2)) (y := v.im)
      le_rfl (le_of_lt hb₂) (by linarith)
    simpa using h
  have hsinb : |Real.sin v.im| < 1 := abs_lt.2 ⟨hsin_gt, hsin_lt⟩
  have hre : (-2 * Complex.sinh v).re = 0 := by
    have hnorm : ‖Complex.exp (-2 * Complex.sinh v)‖ = 1 := by rw [hexp]; simp
    rw [Complex.norm_exp] at hnorm
    have := (Real.exp_eq_one_iff _).1 hnorm
    simpa using this
  have hsinhre : (Complex.sinh v).re = 0 := by
    have h2 : (-2 * Complex.sinh v).re = -2 * (Complex.sinh v).re := by simp
    linarith
  have hvre : v.re = 0 := by
    have h := sinh_re v
    rw [hsinhre, zero_eq_mul] at h
    have hz : Real.sinh v.re = 0 := by
      rcases h with h | h
      · exact h
      · exact absurd h (ne_of_gt hcos)
    exact Real.sinh_eq_zero.1 hz
  have him : (-2 * Complex.sinh v).im = -2 * Real.sin v.im := by
    have h2 : (-2 * Complex.sinh v).im = -2 * (Complex.sinh v).im := by simp
    rw [h2, sinh_im, hvre]
    simp
  have habs : |(-2 * Complex.sinh v).im| < 2 := by
    rw [him, abs_mul]
    norm_num
    linarith [hsinb]
  have hsin : Real.sin (-2 * Complex.sinh v).im = 0 := by
    have h := congrArg Complex.im hexp
    rw [Complex.exp_im] at h
    rw [hre, Real.exp_zero, one_mul] at h
    simpa using h
  have hpi : |(-2 * Complex.sinh v).im| < Real.pi := lt_of_lt_of_le habs Real.two_le_pi
  obtain ⟨h1, h2⟩ := abs_lt.1 hpi
  have him0 : (-2 * Complex.sinh v).im = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 hsin
  have hw0 : (-2 * Complex.sinh v) = 0 := by
    rw [Complex.ext_iff]
    exact ⟨by simpa using hre, by simpa using him0⟩
  rw [hw0, Complex.exp_zero] at hexp
  have hlast : (1 : ℝ) = -1 := by simpa using congrArg Complex.re hexp
  exact absurd hlast (by norm_num)

/- Proof sketch. `analyticStepC = 1 / (1 + exp w)`, `w = -2 sinh v`, is analytic where `1 + exp w ≠ 0` (`AnalyticAt.div`, `Complex.analyticAt_exp`, `Complex.sinh` entire). `exp w = -1` forces `Re w = 0` and `Im w ∈ π + 2πℤ`. With `v = a + ib`, `|b| < π/2`: `Re w = -2 sinh a cos b = 0` forces `a = 0` (`cos b > 0`), and then `Im w = -2 sin b ∈ (-2, 2)`, which contains no odd multiple of `π` (`Real.pi_gt_three`). -/
/-- The holomorphic step is analytic on the strip `|Im v| < π/2`. -/
theorem analyticOnNhd_analyticStepC :
    AnalyticOnNhd ℂ analyticStepC {v : ℂ | |v.im| < Real.pi / 2} := by
  show AnalyticOnNhd ℂ (fun v : ℂ => (1 : ℂ) / (1 + Complex.exp (-2 * Complex.sinh v)))
      {v : ℂ | |v.im| < Real.pi / 2}
  refine AnalyticOnNhd.div analyticOnNhd_const ?_ ?_
  · intro v _
    have hsinh : AnalyticAt ℂ Complex.sinh v := Complex.analyticAt_sinh
    have hmul : AnalyticAt ℂ (fun z : ℂ => (-2 : ℂ) * Complex.sinh z) v :=
      analyticAt_const.mul hsinh
    exact analyticAt_const.add hmul.cexp'
  · intro v hv
    exact oneAddExpNegTwoSinhNeZero hv

end Hilbert16.OneRateLayers
