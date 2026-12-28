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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.ComplexCorrectionPackage
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Continuity
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Decay
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Envelope
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Defect Correction

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

open Complex

/-- The anti-Cauchy–Riemann defect is continuous on an open C1 domain. -/
theorem continuousOn_pathDefect {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (pathDefect f) U := by
  have hd := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (hd.clm_apply continuousOn_const).sub
    (continuousOn_const.mul (hd.clm_apply continuousOn_const))

end

section

open Complex

/-- The defect on the working domain, extended by zero to the plane. -/
noncomputable def zeroExtendedPathDefect (U : Set ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  U.indicator (pathDefect f)

end

section

open Complex

/-- Measurability of the actual zero-extended defect follows from C1
smoothness on the open domain, without assumptions on source summands. -/
theorem aestronglyMeasurable_zeroExtendedPathDefect {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    AEStronglyMeasurable (zeroExtendedPathDefect U f) volume := by
  exact (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
    ((continuousOn_pathDefect hU hf).aestronglyMeasurable hU.measurableSet)

end

section

open Complex

/-- A pointwise defect bound in a half-strip gives the same global envelope
for its extension by zero. -/
theorem norm_zeroExtendedPathDefect_le {U : Set ℂ} {f : ℂ → ℂ}
    {lo hi ub M : ℝ} (hM : 0 ≤ M)
    (hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc lo hi)
    (hbound : ∀ z ∈ U, ‖pathDefect f z‖ ≤ M * Real.exp (-z.re)) (z : ℂ) :
    ‖zeroExtendedPathDefect U f z‖ ≤ M * stripSourceEnvelope lo hi ub z := by
  classical
  by_cases hz : z ∈ U
  · obtain ⟨hleft, him⟩ := hstrip z hz
    simpa only [zeroExtendedPathDefect, indicator_of_mem hz, stripSourceEnvelope,
      indicator_of_mem (show z.re ∈ Ioi ub from hleft), indicator_of_mem him, mul_one]
      using hbound z hz
  · simp only [zeroExtendedPathDefect, indicator_of_notMem hz, norm_zero]
    exact mul_nonneg hM (stripSourceEnvelope_nonneg _ _ _ _)

end

section

open Complex

/-- Correcting the actual C1 defect in a half-strip gives a holomorphic
function, a continuous correction and uniform absolute decay at infinity.
The constant is chosen before the function, its domain and its left start. -/
theorem exists_zeroExtendedPathDefect_correction_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set ℂ) (f : ℂ → ℂ) (lo hi ub M : ℝ),
      IsOpen U → ContDiffOn ℝ 1 f U → lo ≤ hi → 0 ≤ M →
      (∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc lo hi) →
      (∀ z ∈ U, ‖pathDefect f z‖ ≤ M * Real.exp (-z.re)) →
      Integrable (zeroExtendedPathDefect U f) ∧
      DifferentiableOn ℂ (fun z => f z - (Complex.I / 2) *
        areaCauchyTransform (zeroExtendedPathDefect U f) z) U ∧
      Continuous (fun z => (Complex.I / 2) *
        areaCauchyTransform (zeroExtendedPathDefect U f) z) ∧
      (∀ z, ‖(Complex.I / 2) * areaCauchyTransform (zeroExtendedPathDefect U f) z‖ ≤
        C * (1 + (hi - lo)) * M * Real.exp (-ub)) ∧
      Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform (zeroExtendedPathDefect U f) z)
        (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨C, hC, hCauchy⟩ := exists_areaCauchyTransform_strip_bound
  refine ⟨C, hC, ?_⟩
  intro U f lo hi ub M hU hf hwidth hM hstrip hbound
  have hmeas := aestronglyMeasurable_zeroExtendedPathDefect hU hf
  have henv : ∀ᵐ z, ‖zeroExtendedPathDefect U f z‖ ≤ M * stripSourceEnvelope lo hi ub z :=
    Eventually.of_forall (norm_zeroExtendedPathDefect_le hM hstrip hbound)
  obtain ⟨hint, hnorm⟩ := hCauchy lo hi ub M (zeroExtendedPathDefect U f)
    hwidth hM hmeas henv
  have hglobal : ∀ᵐ z, ‖zeroExtendedPathDefect U f z‖ ≤ M * Real.exp (-ub) := by
    filter_upwards [henv] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_left (stripSourceEnvelope_le lo hi ub z) hM)
  refine ⟨hint, ?_, ?_, ?_, ?_⟩
  · apply holomorphic_cauchy_correction_proof U hU f
      (zeroExtendedPathDefect U f) hf hint (M * Real.exp (-ub))
      (mul_nonneg hM (Real.exp_pos _).le) hglobal
    intro z hz
    exact (indicator_of_mem hz (pathDefect f)).symm
  · exact continuous_const.mul (continuous_areaCauchyTransform hint
      (mul_nonneg hM (Real.exp_pos _).le) hglobal)
  · intro z
    calc
      _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect U f) z‖ := by
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        norm_num [norm_div]
      _ ≤ _ := (hnorm z).2
  · simpa only [mul_zero] using
      (tendsto_areaCauchyTransform_of_strip_envelope hwidth hM hmeas henv).const_mul
        (Complex.I / 2)

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
