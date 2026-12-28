import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!
# The product of two numbers near exponentials with phases within sixty degrees
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- The real part of the product of a positive multiple of an exponential with the conjugate of another such product
is the product of the moduli times the cosine of the difference of the imaginary parts. -/
private theorem re_mul_conj_exp (A₁ A₀ : ℝ) (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀) (f g : ℂ) :
    ((A₁ : ℂ) * Complex.exp f * (starRingEnd ℂ) ((A₀ : ℂ) * Complex.exp g)).re
      = ‖(A₁ : ℂ) * Complex.exp f‖ * ‖(A₀ : ℂ) * Complex.exp g‖ * Real.cos (f.im - g.im) := by
  have h1 : (A₁ : ℂ) * Complex.exp f * (starRingEnd ℂ) ((A₀ : ℂ) * Complex.exp g)
      = ((A₁ * A₀ : ℝ) : ℂ) * Complex.exp (f + (starRingEnd ℂ) g) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.exp_add]
    push_cast
    ring
  have h2 : (f + (starRingEnd ℂ) g).re = f.re + g.re := by
    rw [Complex.add_re, Complex.conj_re]
  have h3 : (f + (starRingEnd ℂ) g).im = f.im - g.im := by
    rw [Complex.add_im, Complex.conj_im]
    ring
  have n1 : ‖(A₁ : ℂ) * Complex.exp f‖ = A₁ * Real.exp f.re := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg hA₁]
  have n2 : ‖(A₀ : ℂ) * Complex.exp g‖ = A₀ * Real.exp g.re := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg hA₀]
  rw [h1, Complex.re_ofReal_mul, Complex.exp_re, h2, h3, n1, n2, Real.exp_add]
  ring

/-- Algebraic core: if `X conj Y` has real part at least half of `‖X‖ ‖Y‖`, and `W`, `L` are within `1/32` of `X`, `Y`
(relatively), then `‖W‖ ‖L‖ / 4 ≤ Re (W conj L)`. -/
private theorem quarter_core {W L X Y : ℂ}
    (hre : ‖X‖ * ‖Y‖ * (1 / 2) ≤ (X * (starRingEnd ℂ) Y).re)
    (hW : ‖W - X‖ ≤ (1 / 32 : ℝ) * ‖X‖) (hL : ‖L - Y‖ ≤ (1 / 32 : ℝ) * ‖Y‖) :
    ‖W‖ * ‖L‖ / 4 ≤ (W * (starRingEnd ℂ) L).re := by
  -- Expansion `W conj L = X conj Y + (error)` with `W = X + a`, `L = Y + b`.
  have key : W * (starRingEnd ℂ) L
      = X * (starRingEnd ℂ) Y + ((W - X) * (starRingEnd ℂ) Y + X * (starRingEnd ℂ) (L - Y)
          + (W - X) * (starRingEnd ℂ) (L - Y)) := by
    simp only [map_sub]
    ring
  have e1 : ‖(W - X) * (starRingEnd ℂ) Y‖ ≤ (1 / 32 : ℝ) * ‖X‖ * ‖Y‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hW (norm_nonneg Y)
  have e2 : ‖X * (starRingEnd ℂ) (L - Y)‖ ≤ (1 / 32 : ℝ) * ‖X‖ * ‖Y‖ := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖X‖ * ‖L - Y‖ ≤ ‖X‖ * ((1 / 32 : ℝ) * ‖Y‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg X)
      _ = (1 / 32 : ℝ) * ‖X‖ * ‖Y‖ := by ring
  have e3 : ‖(W - X) * (starRingEnd ℂ) (L - Y)‖ ≤ (1 / 32 : ℝ) * ‖X‖ * ((1 / 32 : ℝ) * ‖Y‖) := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hW hL (norm_nonneg _) (by positivity)
  have hE : ‖(W - X) * (starRingEnd ℂ) Y + X * (starRingEnd ℂ) (L - Y)
      + (W - X) * (starRingEnd ℂ) (L - Y)‖ ≤ (65 / 1024 : ℝ) * (‖X‖ * ‖Y‖) := by
    have h := norm_add₃_le (a := (W - X) * (starRingEnd ℂ) Y) (b := X * (starRingEnd ℂ) (L - Y))
      (c := (W - X) * (starRingEnd ℂ) (L - Y))
    linarith [add_le_add (add_le_add e1 e2) e3]
  have hWn : ‖W‖ ≤ (33 / 32 : ℝ) * ‖X‖ := by
    linarith [norm_sub_norm_le W X]
  have hLn : ‖L‖ ≤ (33 / 32 : ℝ) * ‖Y‖ := by
    linarith [norm_sub_norm_le L Y]
  have hprod : ‖W‖ * ‖L‖ ≤ (33 / 32 : ℝ) * ‖X‖ * ((33 / 32 : ℝ) * ‖Y‖) :=
    mul_le_mul hWn hLn (norm_nonneg _) (by positivity)
  have hEre : -‖(W - X) * (starRingEnd ℂ) Y + X * (starRingEnd ℂ) (L - Y)
      + (W - X) * (starRingEnd ℂ) (L - Y)‖
      ≤ ((W - X) * (starRingEnd ℂ) Y + X * (starRingEnd ℂ) (L - Y)
          + (W - X) * (starRingEnd ℂ) (L - Y)).re :=
    (abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [key, Complex.add_re]
  linarith [hprod, hE, hEre, hre, mul_nonneg (norm_nonneg X) (norm_nonneg Y)]

/- Proof sketch. As `neg_quarter_le_re_mul_conj_of_near_exp` (`NearExpProduct.lean`): put `X := A₁ e^f`, `Y := A₀ e^g`,
`a := W - X`, `b := L - Y`; `W conj L = X conj Y + (a conj Y + X conj b + a conj b)` and
`(X conj Y).re = ‖X‖ ‖Y‖ cos (Im f - Im g) ≥ ‖X‖ ‖Y‖ / 2` (`Complex.exp_conj`, `Complex.exp_add`, `Complex.exp_re`,
`Complex.norm_exp`). The rest has norm `≤ ‖X‖ ‖Y‖ / 15`, and `‖W‖ ‖L‖ ≤ (33/32)² ‖X‖ ‖Y‖` (triangle inequality),
so `(W conj L).re ≥ (1/2 - 1/15) ‖X‖ ‖Y‖ ≥ ‖W‖ ‖L‖ / 4`. -/
/-- Two numbers within `1/32` of positive multiples of exponentials whose phases differ by at most sixty degrees have a
product with the conjugate whose real part is at least a quarter of the product of the moduli. -/
theorem quarter_le_re_mul_conj_of_near_exp {W L f g : ℂ} {A₁ A₀ : ℝ} (hA₁ : 0 < A₁) (hA₀ : 0 < A₀)
    (hW : ‖W - (A₁ : ℂ) * Complex.exp f‖ ≤ (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f‖)
    (hL : ‖L - (A₀ : ℂ) * Complex.exp g‖ ≤ (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp g‖)
    (hcos : 1 / 2 ≤ Real.cos (f.im - g.im)) :
    ‖W‖ * ‖L‖ / 4 ≤ (W * (starRingEnd ℂ) L).re := by
  have hP : 0 ≤ ‖(A₁ : ℂ) * Complex.exp f‖ * ‖(A₀ : ℂ) * Complex.exp g‖ := by positivity
  have hre : ‖(A₁ : ℂ) * Complex.exp f‖ * ‖(A₀ : ℂ) * Complex.exp g‖ * (1 / 2)
      ≤ ((A₁ : ℂ) * Complex.exp f * (starRingEnd ℂ) ((A₀ : ℂ) * Complex.exp g)).re := by
    rw [re_mul_conj_exp A₁ A₀ hA₁.le hA₀.le f g]
    exact mul_le_mul_of_nonneg_left hcos hP
  exact quarter_core hre hW hL

end Hilbert16.MixedLayers
