import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Normalized circle integrals
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `circleIntegral`: `deriv (circleMap 0 R) θ = circleMap 0 R θ * I`
(`deriv_circleMap`). Substitute `θ = 2 * π * t` (`intervalIntegral.integral_comp_mul_left`,
`Real.pi_pos`); `circleMap 0 R (2 * π * t) = (R : ℂ) * exp (2 * π * I * t)` up to
`ofReal` casts and commutativity; pull the constant `2 * π * I` out
(`intervalIntegral.integral_const_mul`) and cancel with `two_pi_I_ne_zero`. -/
private lemma cexp_two_pi_I (t : ℝ) :
    cexp ((↑(2 * Real.pi * t) : ℂ) * I) = cexp (2 * ↑Real.pi * I * ↑t) := by
  congr 1
  push_cast
  ring

private lemma circleMap_zero_two_pi_mul (R t : ℝ) :
    circleMap 0 R (2 * Real.pi * t) = (R : ℂ) * cexp (2 * ↑Real.pi * I * ↑t) := by
  rw [circleMap_zero, cexp_two_pi_I]

private lemma circleIntegral_eq_mul (R : ℝ) (f : ℂ → ℂ) :
    (∮ z in C(0, R), f z) = (2 * Real.pi * I) * normalizedCircleIntegral R f := by
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 R) θ • f (circleMap 0 R θ)) = _
  have h_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 R) θ • f (circleMap 0 R θ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), circleMap 0 R θ * f (circleMap 0 R θ)) * I := by
    have h_eq (θ : ℝ) : deriv (circleMap 0 R) θ • f (circleMap 0 R θ) =
        (circleMap 0 R θ * f (circleMap 0 R θ)) * I := by
      rw [deriv_circleMap, smul_eq_mul, mul_right_comm]
    simp_rw [h_eq]
    exact intervalIntegral.integral_mul_const I _
  rw [h_int]
  let g : ℝ → ℂ := fun θ => circleMap 0 R θ * f (circleMap 0 R θ)
  have h_sub := intervalIntegral.smul_integral_comp_mul_left (2 * Real.pi) (f := g) (a := 0) (b := 1)
  have h0 : (2 * Real.pi) * (0 : ℝ) = 0 := mul_zero _
  have h1 : (2 * Real.pi) * (1 : ℝ) = 2 * Real.pi := mul_one _
  rw [h0, h1] at h_sub
  rw [real_smul] at h_sub
  have h_g (t : ℝ) : g ((2 * Real.pi) * t) =
      (R : ℂ) * cexp (2 * ↑Real.pi * I * ↑t) * f ((R : ℂ) * cexp (2 * ↑Real.pi * I * ↑t)) := by
    dsimp [g]
    rw [circleMap_zero_two_pi_mul]
  simp_rw [h_g] at h_sub
  have h_cast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
  rw [h_cast] at h_sub
  change (2 * (Real.pi : ℂ)) * normalizedCircleIntegral R f = _ at h_sub
  rw [← h_sub]
  ring

/-- The normalized circle integral is `(2πi)⁻¹` times the circle integral. -/
theorem normalizedCircleIntegral_eq (R : ℝ) (f : ℂ → ℂ) :
    normalizedCircleIntegral R f = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, R), f z := by
  rw [circleIntegral_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

end Hilbert16.MixedLayers
