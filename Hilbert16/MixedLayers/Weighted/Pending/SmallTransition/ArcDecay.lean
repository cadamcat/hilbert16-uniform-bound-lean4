import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-!
# Decay inside a sector of opening less than `π`
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. If `θ₁ = θ₂` then `θ = θ₁`. Otherwise `0 < θ₂ - θ₁ < π`, so `sin (θ₂ - θ₁) > 0`
(`Real.sin_pos_of_pos_of_lt_pi`), and `sin (θ₂ - θ) ≥ 0`, `sin (θ - θ₁) ≥ 0` (`Real.sin_nonneg_of_nonneg_of_le_pi`).
The identity `sin (θ₂ - θ₁) exp (θ I) = sin (θ₂ - θ) exp (θ₁ I) + sin (θ - θ₁) exp (θ₂ I)` holds (compare real and
imaginary parts: `Complex.exp_mul_I`, `Real.sin_sub`, `Real.cos_sub`, then `ring_nf` with `sin² + cos² = 1` or a direct
`ring` after expanding; `Complex.ext`). Multiply by `L`, take real parts (real scalars), and divide by
`sin (θ₂ - θ₁) > 0`. -/
/-- In a sector of opening less than `π`, `Re (e^{iθ} L) ≤ 0` holds at every angle if it holds at both edges. -/
theorem re_exp_mul_nonpos_of_edges (L : ℂ) {θ₁ θ₂ θ : ℝ} (hθ₁ : θ₁ ≤ θ) (hθ₂ : θ ≤ θ₂)
    (hwidth : θ₂ < θ₁ + Real.pi) (h₁ : (exp ((θ₁ : ℂ) * I) * L).re ≤ 0)
    (h₂ : (exp ((θ₂ : ℂ) * I) * L).re ≤ 0) : (exp ((θ : ℂ) * I) * L).re ≤ 0 := by
  -- the real part of e^{iφ} L is linear in (cos φ, sin φ) with coefficients (L.re, -L.im)
  have key : ∀ φ : ℝ, (exp ((φ : ℂ) * I) * L).re = Real.cos φ * L.re - Real.sin φ * L.im := by
    intro φ
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [key] at h₁ h₂ ⊢
  rcases eq_or_lt_of_le (hθ₁.trans hθ₂) with heq | hlt
  · -- θ₁ = θ₂ forces θ = θ₁
    have hθe : θ = θ₁ := by linarith
    rw [hθe]
    exact h₁
  · have hs : 0 < Real.sin (θ₂ - θ₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h3 : 0 ≤ Real.sin (θ₂ - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h4 : 0 ≤ Real.sin (θ - θ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    -- sin(θ₂ − θ₁) e^{iθ} = sin(θ₂ − θ) e^{iθ₁} + sin(θ − θ₁) e^{iθ₂}, applied to the linear form
    have iden : Real.sin (θ₂ - θ₁) * (Real.cos θ * L.re - Real.sin θ * L.im)
        = Real.sin (θ₂ - θ) * (Real.cos θ₁ * L.re - Real.sin θ₁ * L.im)
          + Real.sin (θ - θ₁) * (Real.cos θ₂ * L.re - Real.sin θ₂ * L.im) := by
      simp only [Real.sin_sub]
      ring
    have A : Real.sin (θ₂ - θ) * (Real.cos θ₁ * L.re - Real.sin θ₁ * L.im) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h3 h₁
    have B : Real.sin (θ - θ₁) * (Real.cos θ₂ * L.re - Real.sin θ₂ * L.im) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h4 h₂
    have hfin : Real.sin (θ₂ - θ₁) * (Real.cos θ * L.re - Real.sin θ * L.im) ≤ 0 := by
      rw [iden]
      linarith
    by_contra hc
    rw [not_le] at hc
    have hpos := mul_pos hs hc
    linarith

end Hilbert16.MixedLayers
