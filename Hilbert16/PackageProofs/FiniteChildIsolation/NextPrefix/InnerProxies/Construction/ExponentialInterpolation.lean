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
# Exponential Interpolation

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- The relative discrepancy of the two exponential interpolations is
controlled by the logarithm gap, independently of the exponential size. -/
theorem norm_exp_interpolation_ratio_sub_one_le (a b : ℂ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hgap : ‖b - a‖ ≤ 1) :
    ‖((1 - (θ : ℂ)) * Complex.exp a + (θ : ℂ) * Complex.exp b) /
      Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) - 1‖ ≤ 2 * ‖b - a‖ := by
  have ht : ‖(θ : ℂ)‖ = θ := Complex.norm_of_nonneg hθ.1
  have hc : ‖(1 : ℂ) - (θ : ℂ)‖ = 1 - θ := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      Complex.norm_of_nonneg (show 0 ≤ 1 - θ by linarith [hθ.2])
  have hleft : ‖-(θ : ℂ) * (b - a)‖ ≤ ‖b - a‖ := by
    rw [norm_mul, norm_neg, ht]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hright : ‖((1 : ℂ) - (θ : ℂ)) * (b - a)‖ ≤ ‖b - a‖ := by
    rw [norm_mul, hc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1])
  have hleftExp : ‖Complex.exp (-(θ : ℂ) * (b - a)) - 1‖ ≤ 2 * ‖b - a‖ :=
    (Complex.norm_exp_sub_one_le (hleft.trans hgap)).trans
      (mul_le_mul_of_nonneg_left hleft (by norm_num))
  have hrightExp : ‖Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1‖ ≤ 2 * ‖b - a‖ :=
    (Complex.norm_exp_sub_one_le (hright.trans hgap)).trans
      (mul_le_mul_of_nonneg_left hright (by norm_num))
  have ha : Complex.exp a / Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) =
      Complex.exp (-(θ : ℂ) * (b - a)) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  have hb : Complex.exp b / Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) =
      Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  have heq : ((1 - (θ : ℂ)) * Complex.exp a + (θ : ℂ) * Complex.exp b) /
        Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) - 1 =
      (1 - (θ : ℂ)) * (Complex.exp (-(θ : ℂ) * (b - a)) - 1) +
        (θ : ℂ) * (Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1) := by
    calc
      _ = (1 - (θ : ℂ)) * (Complex.exp a /
            Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b)) +
          (θ : ℂ) * (Complex.exp b /
            Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b)) - 1 := by ring
      _ = _ := by rw [ha, hb]; ring
  rw [heq]
  calc
    _ ≤ ‖(1 - (θ : ℂ)) * (Complex.exp (-(θ : ℂ) * (b - a)) - 1)‖ +
        ‖(θ : ℂ) * (Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖Complex.exp (-(θ : ℂ) * (b - a)) - 1‖ +
        θ * ‖Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1‖ := by
      rw [norm_mul, norm_mul, hc, ht]
    _ ≤ (1 - θ) * (2 * ‖b - a‖) + θ * (2 * ‖b - a‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hleftExp (by linarith [hθ.2]))
        (mul_le_mul_of_nonneg_left hrightExp hθ.1)
    _ = _ := by ring

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
