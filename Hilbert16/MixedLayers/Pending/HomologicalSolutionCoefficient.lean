import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:836–850,1084–1092,1130–1135`.

Fix y and let c_m=stateHomologicalMultiplier a m y.h * stateJointTaylorCoefficient F m y. The given multiplier/Cauchy bounds dominate norm(c_m)*rv^m by (2*rho)*(M/B^m*rv^m); all factors are nonnegative. hMajorant.mul_left(2*rho) and Summable.of_nonneg_of_le give the weighted absolute summability of c. Apply hExtract at radius rv and unfold the actual stateHomologicalSolution/stateJointHomologicalInverse summands. The state slice is definitionally the scalar tsum; normalize product association only if needed.
Constants: hExtract/multiplier/Cauchy/geometric majorant are EXPLICIT inputs, permitting an independent foundation check; same target state radius rv. -/
theorem stateHomologicalSolution_coefficient_of_bounds (S : MixedSpec)
    (a : ℂ) (rho rv B M : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hrho : 0 < rho) (hrv : 0 < rv) (hB : 0 < B) (hM : 0 ≤ M)
    (hExtract : ∀ (c : ℕ → ℂ) (r : ℝ), 0 < r →
      Summable (fun m : ℕ => ‖c m‖ * r ^ m) → ∀ q : ℕ,
      iteratedDeriv q (fun v : ℂ => ∑' m : ℕ, c m * v ^ m) 0 / (q.factorial : ℂ) = c q)
    (hMultiplier : ∀ h ∈ Metric.ball (0 : ℂ) rho, ∀ m : ℕ,
      ‖stateHomologicalMultiplier a m h‖ ≤ 2 * rho)
    (F : StateHomologicalPoint S → ℂ)
    (hCauchy : ∀ m y, y ∈ Metric.ball (0 : ℂ) rho ×ˢ U →
      ‖stateJointTaylorCoefficient S F m y‖ ≤ M / B ^ m)
    (hMajorant : Summable (fun m : ℕ => (M / B ^ m) * rv ^ m)) :
    ∀ y ∈ Metric.ball (0 : ℂ) rho ×ˢ U, ∀ m : ℕ,
      stateJointTaylorCoefficient S (stateHomologicalSolution S a F) m y =
        stateHomologicalMultiplier a m y.1 * stateJointTaylorCoefficient S F m y := by
  intro y hy m
  let c : ℕ → ℂ := fun k =>
    stateHomologicalMultiplier a k y.1 * stateJointTaylorCoefficient S F k y
  have hscaled : Summable (fun k : ℕ =>
      (2 * rho) * ((M / B ^ k) * rv ^ k)) := by
    simpa only [mul_assoc] using hMajorant.mul_left (2 * rho)
  have hweighted : Summable (fun k : ℕ => ‖c k‖ * rv ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hscaled
    dsimp [c]
    rw [norm_mul]
    calc
      (‖stateHomologicalMultiplier a k y.1‖ *
          ‖stateJointTaylorCoefficient S F k y‖) * rv ^ k ≤
          ((2 * rho) * (M / B ^ k)) * rv ^ k := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hMultiplier y.1 hy.1 k) (hCauchy k y hy)
                (by positivity) (by positivity))
              (pow_nonneg hrv.le _)
      _ = (2 * rho) * ((M / B ^ k) * rv ^ k) := by ring
  have hcoeff := hExtract c rv hrv hweighted m
  simpa [c, stateJointTaylorCoefficient, stateHomologicalSolution,
    stateJointHomologicalInverse, stateJointHomologicalTerm, mul_assoc] using hcoeff

end Hilbert16.MixedLayers
