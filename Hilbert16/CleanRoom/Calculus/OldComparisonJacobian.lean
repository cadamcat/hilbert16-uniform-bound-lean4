import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.CleanRoom.Calculus.JacobianColumns
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.OriginalComplexColumns
/-! # The contraction margin from the selected old comparison jets -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.LocalElimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

private theorem realUnknownJacobian_strict (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ComplexSpace q →L[ℝ] ComplexSpace q,
      (∀ j, ‖(J.toContinuousLinearMap - D) (Pi.single j (1 : ℂ))‖ ≤ ε) →
      (∀ j, ‖(J.toContinuousLinearMap - D) (Pi.single j Complex.I)‖ ≤ ε) →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp D‖ < (1 / 2 : ℝ) := by
  let K := ‖J.symm.toContinuousLinearMap‖
  let ε := (1 / 4 : ℝ) / ((K + 1) * (2 * q + 1))
  have K_nonneg : 0 ≤ K := norm_nonneg _
  have divisor_pos : 0 < (K + 1) * (2 * (q : ℝ) + 1) := by positivity
  have ε_pos : 0 < ε := div_pos (by norm_num) divisor_pos
  refine ⟨ε, ε_pos, fun D real imaginary => ?_⟩
  have identity : ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp D =
      J.symm.toContinuousLinearMap.comp (J.toContinuousLinearMap - D) := by
    apply ContinuousLinearMap.ext
    intro x
    change x - J.symm (D x) = J.symm (J x - D x)
    simp
  rw [identity]
  calc
    _ ≤ K * ‖J.toContinuousLinearMap - D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * (2 * q * ε) :=
      mul_le_mul_of_nonneg_left (unknownJacobian_norm_le_of_columns _ ε_pos.le real imaginary) K_nonneg
    _ ≤ (K + 1) * ((2 * q + 1) * ε) := by
      refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ε_pos.le
    _ = (1 / 4 : ℝ) := by
      unfold ε
      field_simp [show K + 1 ≠ 0 by positivity, show 2 * (q : ℝ) + 1 ≠ 0 by positivity]
    _ < (1 / 2 : ℝ) := by norm_num

end Hilbert16.CleanRoom
