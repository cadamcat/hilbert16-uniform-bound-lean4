import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealComparisonRoom
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
/-! # Real contraction estimates with a fixed unknown radius -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology ContDiff

/-- Uniform derivative and residual errors pay the strict contraction
estimates on the full fixed real unknown ball.
Source: `04-calculus.tex:675–687`. -/
theorem strictRealComparison_of_errors {p q : ℕ} (equation : Space (p + q) → Space q)
    (ambient : Set (Space (p + q))) (J : Space q ≃L[ℝ] Space q)
    (root : Space q) {r : ℝ} (positive : 0 < r) (y : Space p)
    (limit : Space q → Space q)
    (room : ∀ x ∈ closedBall root r, Fin.append y x ∈ ambient)
    (limitDerivative : ∀ x ∈ closedBall root r,
      ‖J.toContinuousLinearMap - fderiv ℝ limit x‖ ≤ 1 / (8 * (‖J.symm.toContinuousLinearMap‖ + 1)))
    (derivativeError : ∀ x ∈ closedBall root r,
      ‖fderiv ℝ (fun v => equation (Fin.append y v)) x - fderiv ℝ limit x‖ ≤
        1 / (8 * (‖J.symm.toContinuousLinearMap‖ + 1)))
    (limitResidual : ‖limit root‖ ≤ r / (16 * (‖J.symm.toContinuousLinearMap‖ + 1)))
    (residualError : ‖equation (Fin.append y root) - limit root‖ ≤
      r / (16 * (‖J.symm.toContinuousLinearMap‖ + 1))) :
    StrictRealComparison equation ambient J root r y := by
  let K := ‖J.symm.toContinuousLinearMap‖
  let derivativeBound := 1 / (8 * (K + 1))
  let residualBound := r / (16 * (K + 1))
  have hk : 0 ≤ K := norm_nonneg _
  have smallD : K * (derivativeBound + derivativeBound) < (1 / 2 : ℝ) := by
    calc
      _ ≤ (K + 1) * (derivativeBound + derivativeBound) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 4 := by
        dsimp [derivativeBound]
        field_simp [show K + 1 ≠ 0 by positivity]
        <;> ring
      _ < _ := by norm_num
  have smallR : K * (residualBound + residualBound) < r / 4 := by
    calc
      _ ≤ (K + 1) * (residualBound + residualBound) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = r / 8 := by
        dsimp [residualBound]
        field_simp [show K + 1 ≠ 0 by positivity]
        <;> ring
      _ < _ := by linarith
  refine ⟨fun x hx => ⟨room x hx, ?_⟩, ?_⟩
  · let D := fderiv ℝ (fun v => equation (Fin.append y v)) x
    let L := fderiv ℝ limit x
    have split : J.toContinuousLinearMap - D = (J.toContinuousLinearMap - L) + (L - D) := by abel
    have dist : ‖J.toContinuousLinearMap - D‖ ≤ derivativeBound + derivativeBound := by
      rw [split]
      exact (norm_add_le _ _).trans (add_le_add (limitDerivative x hx)
        (by simpa only [norm_sub_rev] using derivativeError x hx))
    have same : ContinuousLinearMap.id ℝ (Space q) - J.symm.toContinuousLinearMap.comp D =
        J.symm.toContinuousLinearMap.comp (J.toContinuousLinearMap - D) := by
      apply ContinuousLinearMap.ext
      intro v
      change v - J.symm (D v) = J.symm (J v - D v)
      simp
    rw [same]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left dist hk)).trans_lt smallD
  · have split : equation (Fin.append y root) = limit root + (equation (Fin.append y root) - limit root) := by abel
    have bound : ‖equation (Fin.append y root)‖ ≤ residualBound + residualBound := by
      conv_lhs => rw [split]
      exact (norm_add_le _ _).trans (add_le_add limitResidual residualError)
    exact ((J.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left bound hk)).trans_lt smallR

#print axioms strictRealComparison_of_errors

end Hilbert16.CleanRoom
