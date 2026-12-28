import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!
# The modulus of a ratio of numbers near exponentials
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. By the triangle inequality `(31/32) A₁ e^{Re f} ≤ ‖W‖ ≤ (33/32) A₁ e^{Re f}` and
`(31/32) A₀ e^{Re g} ≤ ‖L‖ ≤ (33/32) A₀ e^{Re g}` (`Complex.norm_exp`, `Complex.norm_real`), so `L ≠ 0` and
`(31/33) (A₁/A₀) e^{Re f - Re g} ≤ ‖W / L‖ ≤ (33/31) (A₁/A₀) e^{Re f - Re g}` (`norm_div`, `div_le_div`).
`Re f - Re g = Re h + Re (f - g - h)` with `|Re (f - g - h)| ≤ B` (`abs_le`), and `Real.exp_le_exp`,
`Real.exp_add`. -/
/-- The ratio of two numbers within `1/32` of positive multiples of exponentials `e^f`, `e^g` has modulus comparable to
`e^{Re h}` when `f - g - h` has bounded real part. -/
theorem norm_div_near_exp_bounds {W L f g h : ℂ} {A₁ A₀ B : ℝ} (hA₁ : 0 < A₁) (hA₀ : 0 < A₀)
    (hW : ‖W - (A₁ : ℂ) * Complex.exp f‖ ≤ (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f‖)
    (hL : ‖L - (A₀ : ℂ) * Complex.exp g‖ ≤ (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp g‖)
    (htie : |(f - g - h).re| ≤ B) :
    (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-B) * Real.exp h.re ≤ ‖W / L‖ ∧
      ‖W / L‖ ≤ (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp B * Real.exp h.re := by
  -- The norms of the model terms `A₁ e^f` and `A₀ e^g`.
  have hpW : ‖(A₁ : ℂ) * Complex.exp f‖ = A₁ * Real.exp f.re := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg hA₁.le]
  have hpL : ‖(A₀ : ℂ) * Complex.exp g‖ = A₀ * Real.exp g.re := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg hA₀.le]
  rw [hpW] at hW
  rw [hpL] at hL
  -- Two-sided bounds on `‖W‖` and `‖L‖` from the triangle inequality.
  have hWb := abs_le.mp ((abs_norm_sub_norm_le W ((A₁ : ℂ) * Complex.exp f)).trans hW)
  have hLb := abs_le.mp ((abs_norm_sub_norm_le L ((A₀ : ℂ) * Complex.exp g)).trans hL)
  have hWlo : (31 / 32 : ℝ) * (A₁ * Real.exp f.re) ≤ ‖W‖ := by linarith [hWb.1]
  have hWhi : ‖W‖ ≤ (33 / 32 : ℝ) * (A₁ * Real.exp f.re) := by linarith [hWb.2]
  have hLlo : (31 / 32 : ℝ) * (A₀ * Real.exp g.re) ≤ ‖L‖ := by linarith [hLb.1]
  have hLhi : ‖L‖ ≤ (33 / 32 : ℝ) * (A₀ * Real.exp g.re) := by linarith [hLb.2]
  have hApos : 0 < A₀ * Real.exp g.re := mul_pos hA₀ (Real.exp_pos _)
  have hLpos : 0 < ‖L‖ := by linarith
  -- Exponential bookkeeping: `e^{Re f} = e^{Re g} e^{Re h} e^{Re (f - g - h)}`.
  have hdecomp : (f - g - h).re = f.re - g.re - h.re := by
    rw [Complex.sub_re, Complex.sub_re]
  have hexp : Real.exp f.re = Real.exp g.re * Real.exp h.re * Real.exp (f - g - h).re := by
    rw [← Real.exp_add, ← Real.exp_add, hdecomp]
    congr 1
    ring
  have htie' := abs_le.mp htie
  have hD1 : Real.exp (-B) ≤ Real.exp (f - g - h).re := Real.exp_le_exp.mpr htie'.1
  have hD2 : Real.exp (f - g - h).re ≤ Real.exp B := Real.exp_le_exp.mpr htie'.2
  have hr : A₁ / A₀ * A₀ = A₁ := div_mul_cancel₀ A₁ hA₀.ne'
  have hr0 : 0 ≤ A₁ / A₀ := div_nonneg hA₁.le hA₀.le
  rw [norm_div]
  refine ⟨?_, ?_⟩
  · -- lower bound
    rw [le_div_iff₀ hLpos]
    have hM : 0 ≤ (31 / 32 : ℝ) * A₁ * Real.exp h.re * Real.exp g.re :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA₁.le) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hc : 0 ≤ (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-B) * Real.exp h.re :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (Real.exp_pos _).le) (Real.exp_pos _).le
    calc (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-B) * Real.exp h.re * ‖L‖
        ≤ (31 / 33 : ℝ) * (A₁ / A₀) * Real.exp (-B) * Real.exp h.re * ((33 / 32 : ℝ) * (A₀ * Real.exp g.re)) :=
          mul_le_mul_of_nonneg_left hLhi hc
      _ = (31 / 32 : ℝ) * A₁ * Real.exp (-B) * Real.exp h.re * Real.exp g.re := by
          linear_combination ((31 / 32 : ℝ) * Real.exp (-B) * Real.exp h.re * Real.exp g.re) * hr
      _ ≤ (31 / 32 : ℝ) * A₁ * Real.exp (f - g - h).re * Real.exp h.re * Real.exp g.re := by
          have h1 := mul_le_mul_of_nonneg_left hD1 hM
          linarith [h1]
      _ = (31 / 32 : ℝ) * (A₁ * Real.exp f.re) := by
          rw [hexp]
          ring
      _ ≤ ‖W‖ := hWlo
  · -- upper bound
    rw [div_le_iff₀ hLpos]
    have hM' : 0 ≤ (33 / 32 : ℝ) * A₁ * Real.exp g.re * Real.exp h.re :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA₁.le) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hc2 : 0 ≤ (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp B * Real.exp h.re :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (Real.exp_pos _).le) (Real.exp_pos _).le
    calc ‖W‖ ≤ (33 / 32 : ℝ) * (A₁ * Real.exp f.re) := hWhi
      _ = (33 / 32 : ℝ) * A₁ * Real.exp g.re * Real.exp h.re * Real.exp (f - g - h).re := by
          rw [hexp]
          ring
      _ ≤ (33 / 32 : ℝ) * A₁ * Real.exp g.re * Real.exp h.re * Real.exp B := by
          have h1 := mul_le_mul_of_nonneg_left hD2 hM'
          linarith [h1]
      _ = (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp B * Real.exp h.re * ((31 / 32 : ℝ) * (A₀ * Real.exp g.re)) := by
          linear_combination (-(33 / 32 : ℝ) * Real.exp g.re * Real.exp h.re * Real.exp B) * hr
      _ ≤ (33 / 31 : ℝ) * (A₁ / A₀) * Real.exp B * Real.exp h.re * ‖L‖ :=
          mul_le_mul_of_nonneg_left hLlo hc2

end Hilbert16.MixedLayers
