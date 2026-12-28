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
# Log Lift

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- Adjust a prescribed continuous logarithm by the principal logarithm
of the relative perturbation of its exponential. -/
noncomputable def perturbedLogarithm (f h : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z + Complex.log (h z / Complex.exp (f z))

end

section

/-- Any continuous lift through the exponential of a holomorphic function
is holomorphic. No injectivity or connectedness hypothesis is needed. -/
theorem differentiableOn_continuous_logarithm {U : Set ℂ} {f h : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hh : DifferentiableOn ℂ h U)
    (hidentity : ∀ z ∈ U, Complex.exp (f z) = h z) : DifferentiableOn ℂ f U := by
  intro z hz
  have hnonzero : h z ≠ 0 := by
    rw [← hidentity z hz]
    exact Complex.exp_ne_zero _
  have hsmall : ∀ᶠ w in 𝓝 z, ‖f w - f z‖ < Real.pi :=
    ((hf z hz).continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (eventually_norm_sub_lt (f z) Real.pi_pos)
  have heq : f =ᶠ[𝓝 z] (fun w => f z + Complex.log (h w / h z)) := by
    filter_upwards [hU.mem_nhds hz, hsmall] with w hw hclose
    have hangle : |(f w - f z).im| < Real.pi :=
      (Complex.abs_im_le_norm _).trans_lt hclose
    have hquotient : h w / h z = Complex.exp (f w - f z) := by
      rw [← hidentity w hw, ← hidentity z hz, Complex.exp_sub]
    rw [hquotient, Complex.log_exp (abs_lt.mp hangle).1 (abs_lt.mp hangle).2.le]
    ring
  have hslit : h z / h z ∈ Complex.slitPlane := by
    rw [div_self hnonzero]
    exact Complex.one_mem_slitPlane
  have hmodel : DifferentiableAt ℂ (fun w => f z + Complex.log (h w / h z)) z :=
    (differentiableAt_const (f z)).add
      (((hh.differentiableAt (hU.mem_nhds hz)).div_const (h z)).clog hslit)
  exact (hmodel.congr_of_eventuallyEq heq).differentiableWithinAt

end

section

/-- The principal logarithm is bounded by twice the displacement from one
on the closed half-unit disk about one. -/
theorem norm_log_le_two_mul_norm_sub_one {q : ℂ} (hq : ‖q - 1‖ ≤ (1 : ℝ) / 2) :
    ‖Complex.log q‖ ≤ 2 * ‖q - 1‖ := by
  have hsmall : ‖q - 1‖ < 1 := hq.trans_lt (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 0 hsmall
  have heq : (1 : ℂ) + (q - 1) = q := by ring
  have hbound : ‖Complex.log q‖ ≤ ‖q - 1‖ / (1 - ‖q - 1‖) := by
    simpa [heq, Complex.logTaylor, div_eq_mul_inv] using h
  apply hbound.trans
  rw [div_le_iff₀ (show 0 < 1 - ‖q - 1‖ by linarith)]
  nlinarith [mul_nonneg (norm_nonneg (q - 1)) (sub_nonneg.mpr hq)]

end

section

/-- A holomorphic relative perturbation within half a unit of one has a
compatible analytic lift near the prescribed continuous logarithm.
The estimate is pointwise in the actual relative error. -/
theorem perturbedLogarithm_properties {U : Set ℂ} {f h : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hh : DifferentiableOn ℂ h U)
    (hsmall : ∀ z ∈ U, ‖h z / Complex.exp (f z) - 1‖ ≤ (1 : ℝ) / 2) :
    ContinuousOn (perturbedLogarithm f h) U ∧
      AnalyticOnNhd ℂ (perturbedLogarithm f h) U ∧
      (∀ z ∈ U, Complex.exp (perturbedLogarithm f h z) = h z) ∧
      (∀ z ∈ U, ‖perturbedLogarithm f h z - f z‖ ≤
        2 * ‖h z / Complex.exp (f z) - 1‖) := by
  have hslit : ∀ z ∈ U, h z / Complex.exp (f z) ∈ Complex.slitPlane := by
    intro z hz
    have hclose : ‖h z / Complex.exp (f z) - 1‖ < 1 :=
      (hsmall z hz).trans_lt (by norm_num)
    have heq : (1 : ℂ) + (h z / Complex.exp (f z) - 1) =
        h z / Complex.exp (f z) := by ring
    rw [← heq]
    exact Complex.mem_slitPlane_of_norm_lt_one hclose
  have hcontinuous : ContinuousOn (perturbedLogarithm f h) U :=
    hf.add ((hh.continuousOn.div hf.cexp
      (fun z _ => Complex.exp_ne_zero (f z))).clog hslit)
  have hidentity : ∀ z ∈ U, Complex.exp (perturbedLogarithm f h z) = h z := by
    intro z hz
    rw [perturbedLogarithm, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
    exact mul_div_cancel₀ _ (Complex.exp_ne_zero _)
  refine ⟨hcontinuous,
    (differentiableOn_continuous_logarithm hU hcontinuous hh hidentity).analyticOnNhd hU,
    hidentity, ?_⟩
  intro z hz
  simpa only [perturbedLogarithm, add_sub_cancel_left] using
    norm_log_le_two_mul_norm_sub_one (hsmall z hz)

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
