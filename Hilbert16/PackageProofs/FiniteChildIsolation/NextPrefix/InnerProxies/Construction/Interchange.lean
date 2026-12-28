import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Interchange

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The weighted Cauchy kernel is jointly absolutely integrable. No separation
between the parameterized curve and the support of the source is required. -/
theorem integrable_weighted_cauchyKernel {a : ℂ → ℂ} {A : ℝ}
    {γ b : α → ℂ} (hA : 0 ≤ A) (ha : Integrable a)
    (hbound : ∀ᵐ w, ‖a w‖ ≤ A) (hγ : Measurable γ) (hb : Integrable b μ) :
    Integrable (fun p : α × ℂ => b p.1 * (a p.2 / (γ p.1 - p.2)))
      (μ.prod volume) := by
  obtain ⟨C, hC, hkernel⟩ := exists_cauchyKernel_integral_bound
  let B : ℝ := C * (A + ∫ w : ℂ, ‖a w‖)
  have hmeas : AEStronglyMeasurable
      (fun p : α × ℂ => b p.1 * (a p.2 / (γ p.1 - p.2))) (μ.prod volume) :=
    hb.aestronglyMeasurable.comp_fst.mul
      (ha.aestronglyMeasurable.comp_snd.div₀
        ((hγ.comp measurable_fst).sub measurable_snd).aestronglyMeasurable)
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · exact Eventually.of_forall fun t => (hkernel a A hA ha hbound (γ t)).1.const_mul (b t)
  · apply (hb.norm.mul_const B).mono' hmeas.norm.integral_prod_right'
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simp_rw [norm_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hkernel a A hA ha hbound (γ t)).2 (norm_nonneg _)

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
