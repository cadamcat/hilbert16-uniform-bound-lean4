import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.FastHomologicalTaylor
import Hilbert16.MixedLayers.Pending.HomologicalDivisor
import Hilbert16.MixedLayers.Pending.HomologicalMultiplierUniform
import Hilbert16.MixedLayers.Pending.HomologicalSolutionCoefficient
import Hilbert16.MixedLayers.Pending.JointStateTaylorBound
import Hilbert16.MixedLayers.Pending.ScalarSeriesCoefficient
import Hilbert16.MixedLayers.Pending.StateTaylorMajorant
/-! # State coefficient extraction from the actual homological inverse -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Normal convergence identifies all normalized state derivatives of the actual inverse.
Source: `08-mixed.tex:836–850,1084–1092,1130–1135`. -/
theorem stateHomologicalSolution_coefficient (S : MixedSpec)
    (a : ℂ) (rho R rv M : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (_hU : IsOpen U) (hrho : 0 < rho) (hrv : 0 < rv) (hrvR : rv < R)
    (hM : 0 ≤ M) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (F : StateHomologicalPoint S → ℂ) (hF : AnalyticOnNhd ℂ F (stateHomologicalRoom S rho R U))
    (hbound : ∀ x ∈ stateHomologicalRoom S rho R U, ‖F x‖ ≤ M) :
    ∀ y ∈ Metric.ball (0 : ℂ) rho ×ˢ U, ∀ m : ℕ,
      stateJointTaylorCoefficient S (stateHomologicalSolution S a F) m y =
        stateHomologicalMultiplier a m y.1 * stateJointTaylorCoefficient S F m y := by
  let B : ℝ := (rv + R) / 2
  have hB : 0 < B := by dsimp [B]; linarith
  have hrvB : rv < B := by dsimp [B]; linarith
  have hBR : B < R := by dsimp [B]; linarith
  exact stateHomologicalSolution_coefficient_of_bounds S a rho rv B M U hrho hrv hB hM
    normalizedDeriv_tsum_mul_pow
    (stateHomologicalMultiplier_bound_on_disk a rho hrho hsep (stateHomological_divisor_bound a))
    F (stateJointTaylorCoefficient_bound S rho R B M U hB hBR hM F hF hbound)
    (stateTaylorMajorant_spec M B rv hM hB hrv.le hrvB).2.1

end Hilbert16.MixedLayers
