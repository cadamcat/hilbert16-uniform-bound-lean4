import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.SchurBlockInverse
/-! # Inverse of the full derivative after transverse compensation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open ContinuousLinearMap Hilbert16.Blueprint Hilbert16.EliminationNumerics

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem scheduled_split_column (Y : E × ℝ →L[ℝ] G) (v : E × ℝ) :
    Y v = Y (v.1, 0) + v.2 • Y (0, 1) := by
  rw [← map_smul, ← map_add]
  simp

/-- After compensating the lower block, the scalar derivative in
the remaining direction is exactly the Schur complement. Its
reciprocal and the lower inverse bound both rows of the full
inverse. Source: `05-elimination.tex:333–381`. -/
theorem scheduled_compensated_inverse (Y : E × ℝ →L[ℝ] E) (W : E × ℝ →L[ℝ] ℝ)
    (regular : (Y ∘L inl ℝ E ℝ).IsInvertible)
    {width : ℝ} (pos : 0 < width) (lower : width / 4 ≤ |W (scheduledCompensation Y)|) :
    let A := Y ∘L inl ℝ E ℝ
    let B := 4 * width⁻¹ * (1 + ‖W ∘L inl ℝ E ℝ‖ * ‖A.inverse‖)
    (Y.prod W).IsInvertible ∧
      ‖(Y.prod W).inverse‖ ≤ max (‖A.inverse‖ * (1 + ‖Y (0, 1)‖ * B)) B := by
  intro A B
  let c := W ∘L inl ℝ E ℝ
  let b := Y (0, 1)
  let d := W (0, 1)
  have scalar : W (scheduledCompensation Y) = d - c (A.inverse b) := by
    have eq : scheduledCompensation Y = (0, 1) - inl ℝ E ℝ (A.inverse b) := by
      ext <;> simp [scheduledCompensation, A, b]
    rw [eq, map_sub]
    rfl
  have blocks : Y.prod W = completedBlockJacobian A b c d := by
    apply ContinuousLinearMap.ext
    intro v
    change (Y v, W v) = (Y (v.1, 0) + v.2 • Y (0, 1),
      W (v.1, 0) + W (0, 1) * v.2)
    rw [scheduled_split_column Y v, scheduled_split_column W v]
    simp only [smul_eq_mul, mul_comm]
  rw [scalar] at lower
  have ne := abs_pos.mp ((by positivity : 0 < width / 4).trans_le lower)
  have inv : |d - c (A.inverse b)|⁻¹ ≤ 4 * width⁻¹ :=
    (inv_anti₀ (by positivity) lower).trans_eq (by field_simp)
  have bound : |d - c (A.inverse b)|⁻¹ * (1 + ‖c‖ * ‖A.inverse‖) ≤ B :=
    mul_le_mul_of_nonneg_right inv (by positivity)
  rw [blocks]
  refine ⟨(completedBlockJacobian_inverse regular ne).1, ?_⟩
  exact (completedBlockJacobian_inverse_norm regular ne).trans
    (max_le_max (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left bound (norm_nonneg _))) (norm_nonneg _)) bound)

#print axioms scheduled_compensated_inverse

end Hilbert16.CleanRoom.Route
