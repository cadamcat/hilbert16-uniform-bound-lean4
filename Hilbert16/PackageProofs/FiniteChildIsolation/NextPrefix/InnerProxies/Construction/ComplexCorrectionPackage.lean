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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Correction
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Complex Correction Package

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

open Complex

/-- The area Cauchy transform commutes with constant complex multiplication. -/
theorem areaCauchyTransform_const_mul (c : ℂ) (a : ℂ → ℂ) (z : ℂ) :
    areaCauchyTransform (fun w => c * a w) z = c * areaCauchyTransform a z := by
  unfold areaCauchyTransform
  simp_rw [mul_div_assoc, integral_const_mul]
  exact (mul_smul_comm (Real.pi⁻¹ : ℝ) c _).symm

end

section

open Complex

/-- Correcting the actual antiholomorphic defect produces a holomorphic
function, including for sources with jumps outside the working domain. -/
theorem holomorphic_cauchy_correction_proof (U : Set ℂ) (hU : IsOpen U)
    (f a : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f U)
    (ha : Integrable a) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᵐ z, ‖a z‖ ≤ M)
    (hdefect : ∀ z ∈ U,
      fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = a z) :
    DifferentiableOn ℂ
      (fun z => f z - (Complex.I / 2) * Separation.areaCauchyTransform a z) U := by
  let s : ℂ → ℂ := fun z => (Complex.I / 2) * a z
  have hs : Integrable s := ha.const_mul (Complex.I / 2)
  have hsbound : ∀ᵐ z, ‖s z‖ ≤ ‖(Complex.I / 2 : ℂ)‖ * M := by
    filter_upwards [hbound] with z hz
    simpa only [s, norm_mul] using
      mul_le_mul_of_nonneg_left hz (norm_nonneg (Complex.I / 2 : ℂ))
  have hsource : ∀ z ∈ U,
      Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I =
        2 * Complex.I * s z := by
    intro z hz
    calc
      _ = -a z := by linear_combination -(hdefect z hz)
      _ = 2 * Complex.I * s z := by dsimp [s]; ring_nf; simp
  have hcorrected := differentiableOn_sub_areaCauchyTransform hU
    hf.continuousOn (fun z hz =>
      hf.differentiableOn_one.hasFDerivAt (hU.mem_nhds hz))
    hs (mul_nonneg (norm_nonneg _) hM) hsbound hsource
  simpa only [s, areaCauchyTransform_const_mul] using hcorrected

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
