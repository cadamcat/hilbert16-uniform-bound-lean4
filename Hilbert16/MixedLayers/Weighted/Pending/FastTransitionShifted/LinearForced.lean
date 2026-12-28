import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# A forced linear equation with constant coefficient
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set
open scoped Topology

/- Proof sketch. Put `g σ := exp (-a σ) * u σ`; by the product rule `g` has derivative `exp (-a σ) * E σ` within `Icc 0 1`. For
`τ ∈ [0, 1]` and `σ ∈ [0, τ]`, `‖exp (a (τ - σ)) * E σ‖ ≤ ε * exp (max 0 a.re)` since `(a (τ - σ)).re = a.re (τ - σ) ≤ max 0 a.re`.
Apply the mean value inequality (`norm_image_sub_le_of_norm_deriv_le_segment'`) on `[0, τ]` to `σ ↦ exp (a τ) * g σ`, whose
derivative is `exp (a (τ - σ)) * E σ`: `‖exp (a τ) g τ - exp (a τ) g 0‖ ≤ ε exp (max 0 a.re) * τ ≤ ε exp (max 0 a.re)`, and
`exp (a τ) g τ = u τ`, `exp (a τ) g 0 = exp (a τ) u 0`. (`ε ≥ 0` from `hE 0`.) -/
/-- A solution of `u' = a u + E` on `[0, 1]` with `‖E‖ ≤ ε` stays within `ε e^{max 0 (Re a)}` of `e^{a τ} u(0)`. -/
theorem norm_sub_exp_mul_le_of_linear {u E : ℝ → ℂ} {a : ℂ} {ε : ℝ}
    (hu : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (a * u τ + E τ) (Icc 0 1) τ)
    (hE : ∀ τ ∈ Icc (0 : ℝ) 1, ‖E τ‖ ≤ ε) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ‖u τ - Complex.exp (a * τ) * u 0‖ ≤ ε * Real.exp (max 0 a.re) := by
  intro τ hτ
  have hτ0 : 0 ≤ τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hE 0 ⟨le_rfl, zero_le_one⟩)
  have hC : 0 ≤ ε * Real.exp (max 0 a.re) := mul_nonneg hε (Real.exp_pos _).le
  -- derivative of σ ↦ e^{a(τ-σ)} u σ on [0, τ]
  have hderiv : ∀ σ ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s : ℝ => Complex.exp (a * ((τ - s : ℝ) : ℂ)) * u s)
        (Complex.exp (a * ((τ - σ : ℝ) : ℂ)) * E σ) (Icc (0 : ℝ) τ) σ := by
    intro σ hσ
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans hτ1⟩
    have hu' : HasDerivWithinAt u (a * u σ + E σ) (Icc (0 : ℝ) τ) σ :=
      (hu σ hσ1).mono (Icc_subset_Icc_right hτ1)
    have hlin : HasDerivAt (fun s : ℝ => a * ((τ - s : ℝ) : ℂ)) (-a) σ := by
      have h1 : HasDerivAt (fun s : ℝ => τ - s) (-1) σ := by
        simpa using (hasDerivAt_id σ).const_sub τ
      have h2 : HasDerivAt (fun s : ℝ => ((τ - s : ℝ) : ℂ)) (-1) σ := by
        simpa using h1.ofReal_comp
      simpa using h2.const_mul a
    have he : HasDerivWithinAt (fun s : ℝ => Complex.exp (a * ((τ - s : ℝ) : ℂ)))
        (Complex.exp (a * ((τ - σ : ℝ) : ℂ)) * (-a)) (Icc (0 : ℝ) τ) σ :=
      hlin.cexp.hasDerivWithinAt
    have hprod := he.mul hu'
    convert hprod using 1
    ring
  -- the derivative is bounded by ε e^{max 0 Re a} on [0, τ]
  have hbound : ∀ σ ∈ Ico (0 : ℝ) τ,
      ‖Complex.exp (a * ((τ - σ : ℝ) : ℂ)) * E σ‖ ≤ ε * Real.exp (max 0 a.re) := by
    intro σ hσ
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, by linarith [hσ.2]⟩
    have hE' : ‖E σ‖ ≤ ε := hE σ hσ1
    have hre : (a * ((τ - σ : ℝ) : ℂ)).re = a.re * (τ - σ) := by
      simp [Complex.mul_re]
    have hexp : a.re * (τ - σ) ≤ max 0 a.re := by
      rcases le_total 0 a.re with h | h
      · rw [max_eq_right h]
        nlinarith [mul_nonneg h (sub_nonneg.mpr hτ1), mul_nonneg h hσ.1]
      · rw [max_eq_left h]
        nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hσ.2.le)]
    rw [norm_mul, Complex.norm_exp, hre]
    calc Real.exp (a.re * (τ - σ)) * ‖E σ‖
        ≤ Real.exp (max 0 a.re) * ε :=
          mul_le_mul (Real.exp_le_exp.mpr hexp) hE' (norm_nonneg _) (Real.exp_pos _).le
      _ = ε * Real.exp (max 0 a.re) := mul_comm _ _
  -- mean value inequality on [0, τ]
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound τ ⟨hτ0, le_rfl⟩
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    sub_zero] at key
  have hCτ : ε * Real.exp (max 0 a.re) * τ ≤ ε * Real.exp (max 0 a.re) :=
    mul_le_of_le_one_right hC hτ1
  exact key.trans hCτ

end Hilbert16.MixedLayers
