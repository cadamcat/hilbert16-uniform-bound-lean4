import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.ComparisonStripBackgrounds
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Vertical Taylor estimates for a prepared determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- The same second derivative bound controls both the vertical linear
approximation and the change in complex derivative. This applies to
each logarithm and to each signed logarithmic gap on its actual segment.
Source: `02-flags.tex:389–404,532–552`. -/
theorem holomorphic_verticalTaylor_norm {g : ℂ → ℂ} {U : Set ℂ} (openU : IsOpen U)
    (analytic : AnalyticOnNhd ℂ g U) {u v M : ℝ}
    (segment : ∀ t ∈ uIcc 0 v, (u : ℂ) + Complex.I * t ∈ U)
    (curvature : ∀ t ∈ uIcc 0 v, ‖iteratedDeriv 2 g ((u : ℂ) + Complex.I * t)‖ ≤ M) :
    ‖g ((u : ℂ) + Complex.I * v) - (g u + Complex.I * v * deriv g u)‖ ≤ M * |v| ^ 2 ∧
    ‖deriv g ((u : ℂ) + Complex.I * v) - deriv g u‖ ≤ M * |v| := by
  have realPoint : (0 : ℂ) + (u : ℂ) * 1 ∈ U := by
    simpa using segment 0 left_mem_uIcc
  have realDerivative : realJet 1 (fun t : ℝ => g t) u = deriv g u := by
    simpa only [one_pow, one_mul, mul_one, zero_add, iteratedDeriv_one] using
      holomorphicLine_realJet openU analytic u 1 0 1 realPoint
  have linear : realTaylor 1 (fun t : ℝ => g t) u v = g u + Complex.I * v * deriv g u := by
    simp only [realTaylor, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
      show ∀ f : ℝ → ℂ, realJet 0 f = f from fun _ => rfl, realDerivative]
  have value := holomorphic_taylor_comparison openU analytic.differentiableOn
    (ref := fun t : ℝ => g t) EventuallyEq.rfl 1 segment curvature 0 (Nat.zero_le _)
  have derivativeCurvature (t : ℝ) (ht : t ∈ uIcc 0 v) :
      ‖iteratedDeriv 1 (deriv g) ((u : ℂ) + Complex.I * t)‖ ≤ M := by
    rw [← iteratedDeriv_succ']
    exact curvature t ht
  have derivative := holomorphic_taylor_comparison openU analytic.deriv.differentiableOn
    (ref := fun t : ℝ => deriv g t) EventuallyEq.rfl 0 segment derivativeCurvature 0 le_rfl
  refine ⟨?_, ?_⟩
  · simpa only [show 1 + 1 - 0 = 2 by decide, show ∀ f : ℝ → ℂ, realJet 0 f = f from fun _ => rfl,
      linear] using value
  · simpa only [show 0 + 1 - 0 = 1 by decide, pow_one, realTaylor, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      show ∀ f : ℝ → ℂ, realJet 0 f = f from fun _ => rfl] using derivative

#print axioms holomorphic_verticalTaylor_norm

end Hilbert16.CleanRoom
