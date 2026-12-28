import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalCoefficients
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.FastHomologicalJoint
import Hilbert16.MixedLayers.FastHomologicalTaylor
import Hilbert16.MixedLayers.FastInputRhs
import Hilbert16.MixedLayers.Pending.FastFieldJointAnalytic
import Hilbert16.MixedLayers.Pending.HomologicalDivisor
import Hilbert16.MixedLayers.Pending.HomologicalTaylor
import Hilbert16.MixedLayers.Pending.HomologicalTermAnalytic
import Hilbert16.MixedLayers.Pending.HomologicalTermBound
import Hilbert16.MixedLayers.Pending.InputInverseSlopeInitial
import Hilbert16.MixedLayers.Pending.InputJointRhsCoefficient
import Hilbert16.MixedLayers.Pending.NormalSeriesFiniteDim
import Hilbert16.MixedLayers.Pending.NormalSeriesPi
import Hilbert16.MixedLayers.Pending.StateJointDerivativeAnalytic
/-! # Normal joint analyticity of the positive-state inverse -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The positive-state inverse is jointly analytic on one fixed product room.
Source: `08-mixed.tex:836–850,1084–1092`. -/
theorem stateHomologicalInverse_analytic (S : MixedSpec)
    (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hU : IsOpen U) (hrho : 0 < rho) (hrv : 0 < rv) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (f : ℕ → ComplexSpace S.ordinaryDimension → ℂ) (b : ℕ → ℝ)
    (hs : Summable (fun m => b m * rv ^ m)) (hb : ∀ m, 0 ≤ b m)
    (hf : ∀ m, AnalyticOnNhd ℂ (f m) U) (hbound : ∀ m eta, eta ∈ U → ‖f m eta‖ ≤ b m) :
    AnalyticOnNhd ℂ (stateHomologicalInverse S a f) (stateHomologicalRoom S rho rv U) ∧
      ∀ x ∈ stateHomologicalRoom S rho rv U,
        ‖stateHomologicalInverse S a f x‖ ≤ (2 * rho) * ∑' m : ℕ, b m * rv ^ m := by
  have hopen : IsOpen (stateHomologicalRoom S rho rv U) :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.prod hU)
  have hn := normalSeries_finiteDimensional_analytic_bound
    (fun d V hV F c hc hc0 hF hB => normalSeries_pi_analytic_bound hV F c hc hc0 hF hB)
    hopen (stateHomologicalTerm S a f) (fun m => (2 * rho) * (b m * rv ^ m))
    (hs.mul_left (2 * rho))
    (fun m => mul_nonneg (by positivity) (mul_nonneg (hb m) (pow_nonneg hrv.le m)))
    (stateHomologicalTerm_analytic S a rho rv U hrho hsep (stateHomological_divisor_bound a) f hf)
    (stateHomologicalTerm_bound S a rho rv U hrho hrv hsep (stateHomological_divisor_bound a) f b hb hbound)
  refine ⟨hn.1, ?_⟩
  intro x hx
  simpa only [stateHomologicalInverse, tsum_mul_left] using hn.2 x hx

/-- Analytic inverse and scalar coefficient tools for the actual input germ.
Source: `08-mixed.tex:836–850,1084–1092`. -/
theorem fastInputHomologicalTools (S : MixedSpec) : FastInputHomologicalTools S :=
  ⟨stateHomologicalInverse_analytic S, stateHomologicalMultiplier_coefficient,
    stateJointHomologicalInverse_analytic S, inverseSlopeInputCoefficient_actual S,
    inverseSlopeInputCoefficient_initial S, stateHomologicalSolution_analytic S, stateHomologicalSolution_coefficient S,
    fastField_joint_analytic S, stateJointDerivative_analytic S,
    inputJointRhs_analytic_of_rows S, inputJointRhs_stateCoefficient S⟩

end Hilbert16.MixedLayers
