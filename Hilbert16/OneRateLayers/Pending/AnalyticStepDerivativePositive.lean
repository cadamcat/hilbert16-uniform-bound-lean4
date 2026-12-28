import Hilbert16.OneRateLayers.AnalyticStep
/-! # Positivity of the interpolation profile derivative -/

noncomputable section

namespace Hilbert16.OneRateLayers

/-- Differentiating the reciprocal of `1 + exp (-2 * sinh v)` gives
`2 * cosh v * exp (-2 * sinh v) / (1 + exp (-2 * sinh v)) ^ 2`. -/
private lemma deriv_analyticStep (v : ℝ) :
    deriv analyticStep v =
      2 * Real.cosh v * Real.exp (-2 * Real.sinh v) /
        (1 + Real.exp (-2 * Real.sinh v)) ^ 2 := by
  have hsinh : HasDerivAt (fun w : ℝ => Real.sinh w) (Real.cosh v) v :=
    Real.hasDerivAt_sinh v
  have harg : HasDerivAt (fun w : ℝ => -2 * Real.sinh w) (-2 * Real.cosh v) v :=
    hsinh.const_mul (-2)
  have hexp : HasDerivAt (fun w : ℝ => Real.exp (-2 * Real.sinh w))
      (Real.exp (-2 * Real.sinh v) * (-2 * Real.cosh v)) v :=
    harg.exp
  have hden : HasDerivAt (fun w : ℝ => 1 + Real.exp (-2 * Real.sinh w))
      (Real.exp (-2 * Real.sinh v) * (-2 * Real.cosh v)) v :=
    hexp.const_add 1
  have hne : 1 + Real.exp (-2 * Real.sinh v) ≠ 0 := by
    positivity
  have hinv : HasDerivAt (fun w : ℝ => (1 + Real.exp (-2 * Real.sinh w))⁻¹)
      (-(Real.exp (-2 * Real.sinh v) * (-2 * Real.cosh v)) /
        (1 + Real.exp (-2 * Real.sinh v)) ^ 2) v :=
    hden.inv hne
  have hfun : analyticStep = fun w : ℝ => (1 + Real.exp (-2 * Real.sinh w))⁻¹ := by
    funext w
    simp only [analyticStep, one_div]
  have hnum : -(Real.exp (-2 * Real.sinh v) * (-2 * Real.cosh v)) =
      2 * Real.cosh v * Real.exp (-2 * Real.sinh v) := by
    ring
  rw [hfun, hinv.deriv, hnum]

/-- The interpolation profile has a strictly positive derivative everywhere.
Source: `03-separation.tex:174–204`; `07-regular.tex:511–526`.
Differentiate the reciprocal of `1 + exp (-2 * sinh v)` using its positive
denominator. The derivative is
`2 * cosh v * exp (-2 * sinh v) / (1 + exp (-2 * sinh v)) ^ 2`;
every factor is positive. Use the resulting `HasDerivAt` to identify `deriv`. -/
theorem analyticStep_deriv_positive (v : ℝ) : 0 < deriv analyticStep v := by
  rw [deriv_analyticStep]
  positivity

end Hilbert16.OneRateLayers
