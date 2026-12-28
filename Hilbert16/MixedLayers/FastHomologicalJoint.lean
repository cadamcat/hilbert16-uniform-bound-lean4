import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.Pending.HomologicalDivisor
import Hilbert16.MixedLayers.Pending.InputInverseSlopeInitial
import Hilbert16.MixedLayers.Pending.InputInverseSlopeIterate
import Hilbert16.MixedLayers.Pending.InputInverseSlopeStep
import Hilbert16.MixedLayers.Pending.JointHomologicalTermAnalytic
import Hilbert16.MixedLayers.Pending.JointHomologicalTermBound
import Hilbert16.MixedLayers.Pending.NormalSeriesFiniteDim
import Hilbert16.MixedLayers.Pending.NormalSeriesPi
/-! # Joint input inverses and the canonical coefficient recursion -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The state inverse remains normally analytic when its right side depends on inverse slope.
Source: `08-mixed.tex:836–850,1084–1092`. -/
theorem stateJointHomologicalInverse_analytic (S : MixedSpec)
    (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hU : IsOpen U) (hrho : 0 < rho) (hrv : 0 < rv) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (f : ℕ → (ℂ × ComplexSpace S.ordinaryDimension) → ℂ) (b : ℕ → ℝ)
    (hs : Summable (fun m => b m * rv ^ m)) (hb : ∀ m, 0 ≤ b m)
    (hf : ∀ m, AnalyticOnNhd ℂ (f m) (Metric.ball (0 : ℂ) rho ×ˢ U))
    (hbound : ∀ m y, y ∈ Metric.ball (0 : ℂ) rho ×ˢ U → ‖f m y‖ ≤ b m) :
    AnalyticOnNhd ℂ (stateJointHomologicalInverse S a f) (stateHomologicalRoom S rho rv U) ∧
      ∀ x ∈ stateHomologicalRoom S rho rv U,
        ‖stateJointHomologicalInverse S a f x‖ ≤ (2 * rho) * ∑' m : ℕ, b m * rv ^ m := by
  have hopen : IsOpen (stateHomologicalRoom S rho rv U) :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.prod hU)
  have hn := normalSeries_finiteDimensional_analytic_bound
    (fun d V hV F c hc hc0 hF hB => normalSeries_pi_analytic_bound hV F c hc hc0 hF hB)
    hopen (stateJointHomologicalTerm S a f) (fun m => (2 * rho) * (b m * rv ^ m))
    (hs.mul_left (2 * rho))
    (fun m => mul_nonneg (by positivity) (mul_nonneg (hb m) (pow_nonneg hrv.le m)))
    (stateJointHomologicalTerm_analytic S a rho rv U hrho hsep
      (stateHomological_divisor_bound a) f hf)
    (stateJointHomologicalTerm_bound S a rho rv U hrho hrv hsep
      (stateHomological_divisor_bound a) f b hb hbound)
  refine ⟨hn.1, ?_⟩
  intro x hx
  simpa only [stateJointHomologicalInverse, tsum_mul_left] using hn.2 x hx

/-- Away from inverse slope zero the regularized candidate is the original input coefficient.
Source: `08-mixed.tex:836–850,1084–1092`. -/
theorem inverseSlopeInputCoefficient_actual (S : MixedSpec) (h : ℂ) (hh : h ≠ 0)
    (eta : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S) (m : ℕ) :
    inverseSlopeInputCoefficient S h eta μ m = fastInputCoeff S h⁻¹ eta μ m := by
  exact congrFun (inverseSlopeInputIter_eq S (inverseSlopeInputStep_eq S)
    (additiveFastDegree μ + 1) h hh eta) (μ, m)

end Hilbert16.MixedLayers
