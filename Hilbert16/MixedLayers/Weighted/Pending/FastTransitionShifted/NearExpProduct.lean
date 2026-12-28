import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!
# The product of two numbers near exponentials in one half-plane
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- For positive real `A₁, A₀` and complex `f, g` with `cos (Im f - Im g) ≥ 0`, the real part of
`(A₁ e^f) · conj (A₀ e^g)` is nonnegative. -/
private lemma re_nonneg_mul_conj_exp {A₁ A₀ : ℝ} (hA₁ : 0 < A₁) (hA₀ : 0 < A₀) {f g : ℂ}
    (hcos : 0 ≤ Real.cos (f.im - g.im)) :
    0 ≤ (((A₁ : ℂ) * Complex.exp f) * (starRingEnd ℂ) ((A₀ : ℂ) * Complex.exp g)).re := by
  have h1 : ((A₁ : ℂ) * Complex.exp f) * (starRingEnd ℂ) ((A₀ : ℂ) * Complex.exp g)
      = ((A₁ * A₀ : ℝ) : ℂ) * Complex.exp (f + starRingEnd ℂ g) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.exp_add]
    push_cast
    ring
  rw [h1, Complex.re_ofReal_mul, Complex.exp_re, Complex.add_im, Complex.conj_im, ← sub_eq_add_neg]
  exact mul_nonneg (mul_pos hA₁ hA₀).le (mul_nonneg (Real.exp_pos _).le hcos)

/- Proof sketch. Put `X := A₁ e^f`, `Y := A₀ e^g`, `a := W - X`, `b := L - Y`, so `‖a‖ ≤ ‖X‖ / 32`, `‖b‖ ≤ ‖Y‖ / 32`.
`W conj L = X conj Y + (a conj Y + X conj b + a conj b)`. `X conj Y = A₁ A₀ exp (f + conj g)` (`Complex.exp_conj`,
`Complex.exp_add`), whose real part is `A₁ A₀ e^{Re f + Re g} cos (Im f - Im g) ≥ 0` (`Complex.exp_re`, `hcos`).
The rest has norm `≤ (1/32 + 1/32 + 1/1024) ‖X‖ ‖Y‖ ≤ ‖X‖ ‖Y‖ / 15`, and `‖W‖ ‖L‖ ≥ (31/32)² ‖X‖ ‖Y‖`
(triangle inequality), hence `(W conj L).re ≥ -‖X‖ ‖Y‖ / 15 ≥ -‖W‖ ‖L‖ / 4` (`Complex.re_le_norm`, `nlinarith` on
the norms, all nonnegative). -/
/-- Two numbers within `1/32` of positive multiples of exponentials whose phases differ by at most a right angle have a
product with the conjugate whose real part is at least `-1/4` of the product of the moduli. -/
theorem neg_quarter_le_re_mul_conj_of_near_exp {W L f g : ℂ} {A₁ A₀ : ℝ} (hA₁ : 0 < A₁) (hA₀ : 0 < A₀)
    (hW : ‖W - (A₁ : ℂ) * Complex.exp f‖ ≤ (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f‖)
    (hL : ‖L - (A₀ : ℂ) * Complex.exp g‖ ≤ (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp g‖)
    (hcos : 0 ≤ Real.cos (f.im - g.im)) :
    -(‖W‖ * ‖L‖ / 4) ≤ (W * (starRingEnd ℂ) L).re := by
  have hpos := re_nonneg_mul_conj_exp hA₁ hA₀ hcos
  set X : ℂ := (A₁ : ℂ) * Complex.exp f with hX
  set Y : ℂ := (A₀ : ℂ) * Complex.exp g with hY
  -- exact expansion W conj L = X conj Y + E
  have hid : W * (starRingEnd ℂ) L
      = X * (starRingEnd ℂ) Y
        + ((W - X) * (starRingEnd ℂ) Y + X * (starRingEnd ℂ) (L - Y)
          + (W - X) * (starRingEnd ℂ) (L - Y)) := by
    rw [map_sub]
    ring
  set E : ℂ := (W - X) * (starRingEnd ℂ) Y + X * (starRingEnd ℂ) (L - Y)
    + (W - X) * (starRingEnd ℂ) (L - Y) with hE
  -- bounds on the error terms
  have h1 : ‖(W - X) * (starRingEnd ℂ) Y‖ ≤ (1 / 32 : ℝ) * ‖X‖ * ‖Y‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  have h2 : ‖X * (starRingEnd ℂ) (L - Y)‖ ≤ ‖X‖ * ((1 / 32 : ℝ) * ‖Y‖) := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)
  have h3 : ‖(W - X) * (starRingEnd ℂ) (L - Y)‖ ≤ (1 / 32 : ℝ) * ‖X‖ * ((1 / 32 : ℝ) * ‖Y‖) := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hW hL (norm_nonneg _) (by positivity)
  have hEn : ‖E‖ ≤ (65 / 1024 : ℝ) * (‖X‖ * ‖Y‖) := by
    have htri := norm_add₃_le (a := (W - X) * (starRingEnd ℂ) Y)
      (b := X * (starRingEnd ℂ) (L - Y)) (c := (W - X) * (starRingEnd ℂ) (L - Y))
    rw [hE]
    linarith [h1, h2, h3, htri]
  -- real part of E is bounded below by -‖E‖
  have hEre : -‖E‖ ≤ E.re := neg_le_of_abs_le (Complex.abs_re_le_norm E)
  -- lower bounds on ‖W‖ and ‖L‖
  have hWn : (31 / 32 : ℝ) * ‖X‖ ≤ ‖W‖ := by
    have := norm_sub_norm_le X W
    rw [norm_sub_rev] at this
    linarith [hW]
  have hLn : (31 / 32 : ℝ) * ‖Y‖ ≤ ‖L‖ := by
    have := norm_sub_norm_le Y L
    rw [norm_sub_rev] at this
    linarith [hL]
  have hprod : (31 / 32 : ℝ) * ‖X‖ * ((31 / 32 : ℝ) * ‖Y‖) ≤ ‖W‖ * ‖L‖ :=
    mul_le_mul hWn hLn (by positivity) (norm_nonneg _)
  have hXY : 0 ≤ ‖X‖ * ‖Y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  -- assemble
  have hre : (W * (starRingEnd ℂ) L).re = (X * (starRingEnd ℂ) Y).re + E.re := by
    rw [hid, Complex.add_re]
  linarith [hpos, hre, hEre, hEn, hprod, hXY]

end Hilbert16.MixedLayers
