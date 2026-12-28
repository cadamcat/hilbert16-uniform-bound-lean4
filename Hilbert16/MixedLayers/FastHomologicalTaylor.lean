import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.FastHomologicalJoint
import Hilbert16.MixedLayers.Pending.JointStateTaylorAnalytic
import Hilbert16.MixedLayers.Pending.JointStateTaylorBound
import Hilbert16.MixedLayers.Pending.StateTaylorMajorant
/-! # Uniform Taylor majorants for analytic input right sides -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A bounded analytic right side supplies the normally analytic positive-state solution
on every strict state subdisk, with fixed inverse-slope and parameter boxes.
Source: `08-mixed.tex:836–850,1084–1092,1130–1135`. -/
theorem stateHomologicalSolution_analytic (S : MixedSpec)
    (a : ℂ) (rho R rv M : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hU : IsOpen U) (hrho : 0 < rho) (hrv : 0 < rv) (hrvR : rv < R)
    (hM : 0 ≤ M) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (F : StateHomologicalPoint S → ℂ) (hF : AnalyticOnNhd ℂ F (stateHomologicalRoom S rho R U))
    (hbound : ∀ x ∈ stateHomologicalRoom S rho R U, ‖F x‖ ≤ M) :
    AnalyticOnNhd ℂ (stateHomologicalSolution S a F) (stateHomologicalRoom S rho rv U) ∧
      ∀ x ∈ stateHomologicalRoom S rho rv U,
        ‖stateHomologicalSolution S a F x‖ ≤ (2 * rho) * (M / (1 - rv / ((rv + R) / 2))) := by
  let B : ℝ := (rv + R) / 2
  have hR : 0 < R := hrv.trans hrvR
  have hB : 0 < B := by dsimp [B]; linarith
  have hrvB : rv < B := by dsimp [B]; linarith
  have hBR : B < R := by dsimp [B]; linarith
  have hmajor := stateTaylorMajorant_spec M B rv hM hB hrv.le hrvB
  have hn := stateJointHomologicalInverse_analytic S a rho rv U hU hrho hrv hsep
    (stateJointTaylorCoefficient S F) (fun m => M / B ^ m)
    hmajor.2.1 hmajor.1
    (stateJointTaylorCoefficient_analytic S rho R U hU hR F hF)
    (stateJointTaylorCoefficient_bound S rho R B M U hB hBR hM F hF hbound)
  refine ⟨hn.1, ?_⟩
  intro x hx
  simpa only [stateHomologicalSolution, hmajor.2.2] using hn.2 x hx

end Hilbert16.MixedLayers
