import Hilbert16.CleanRoom.SchurBlockInverse
import Hilbert16.CleanRoom.SchurWidthBounds
import Hilbert16.CleanRoom.SchurWidthDerivative
/-! # Invertibility of the completed physical map -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open ContinuousLinearMap Filter
open scoped Topology

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem apply_transverse_columns (D : (E × ℝ) →L[ℝ] H) (v : E × ℝ) :
    D v = D (v.1, 0) + v.2 • D (0, 1) := by
  have split : v = (v.1, 0) + v.2 • ((0, 1) : E × ℝ) := by simp
  conv_lhs => rw [split, map_add, map_smul]

private theorem physical_derivative_blocks {Y : E × ℝ → E} {W : E × ℝ → ℝ} {z : E × ℝ}
    (lowerDiff : DifferentiableAt ℝ Y z) (widthDiff : DifferentiableAt ℝ W z) :
    fderiv ℝ (fun x => (Y x, W x)) z =
      completedBlockJacobian (fderiv ℝ Y z ∘L inl ℝ E ℝ) (fderiv ℝ Y z (0, 1))
        (fderiv ℝ W z ∘L inl ℝ E ℝ) (fderiv ℝ W z (0, 1)) := by
  rw [(lowerDiff.hasFDerivAt.prodMk widthDiff.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ Y z v, fderiv ℝ W z v) =
    (fderiv ℝ Y z (v.1, 0) + v.2 • fderiv ℝ Y z (0, 1),
      fderiv ℝ W z (v.1, 0) + fderiv ℝ W z (0, 1) * v.2)
  rw [apply_transverse_columns (fderiv ℝ Y z) v, apply_transverse_columns (fderiv ℝ W z) v]
  simp [smul_eq_mul, mul_comm]

private theorem scalar_schur_from_tangent (A : E →L[ℝ] E) (b : E) (D : E × ℝ →L[ℝ] ℝ) :
    D (-A.inverse b, 1) = D (0, 1) - (D ∘L inl ℝ E ℝ) (A.inverse b) := by
  rw [apply_transverse_columns D]
  have negative : ((-A.inverse b, 0) : E × ℝ) = - (A.inverse b, 0) := by simp
  rw [negative, map_neg, one_smul]
  change -(D (A.inverse b, 0)) + D (0, 1) = D (0, 1) - D (A.inverse b, 0)
  ring

/-- The derivative of the completed physical map is invertible when the
direct logarithmic derivative dominates the record contribution and the
current-width feedback keeps the denominator a unit. The scale is the
exponential factor of the completed width identity. The amplitude is
constant for a promotion and is the transverse input for a thickness.
Source: `05-elimination.tex:354–381,917–929`. -/
theorem completed_physical_inverse {Y : E × ℝ → E} {W : E × ℝ → ℝ} {R : E × ℝ → G}
    {amplitude : ℝ → ℝ} {logWidth : E × ℝ × G × ℝ → ℝ} {z : E × ℝ}
    (lowerDiff : DifferentiableAt ℝ Y z) (widthDiff : DifferentiableAt ℝ W z)
    (recordDiff : DifferentiableAt ℝ R z) (amplitudeDiff : DifferentiableAt ℝ amplitude z.2)
    (logDiff : DifferentiableAt ℝ logWidth (Y z, W z, R z, z.2))
    (lowerInverse : (fderiv ℝ Y z ∘L inl ℝ E ℝ).IsInvertible)
    (exactWidth : W =ᶠ[𝓝 z] fun x =>
      amplitude x.2 * Real.exp (logWidth (Y x, W x, R x, x.2))) :
    let A := fderiv ℝ Y z ∘L inl ℝ E ℝ
    let b := fderiv ℝ Y z (0, 1)
    let v : E × ℝ := (-A.inverse b, 1)
    let K := fderiv ℝ R z v
    let L := fderiv ℝ logWidth (Y z, W z, R z, z.2)
    |W z * L (0, 1, 0, 0)| ≤ 1 / 2 →
    1 ≤ |deriv amplitude z.2 + amplitude z.2 * L (0, 0, 0, 1)| →
    |amplitude z.2 * L (0, 0, K, 0)| ≤ 1 / 2 →
    (fderiv ℝ (fun x => (Y x, W x)) z).IsInvertible ∧
      Real.exp (logWidth (Y z, W z, R z, z.2)) / 4 ≤ |fderiv ℝ W z v| := by
  dsimp only
  intro feedback direct correction
  let A := fderiv ℝ Y z ∘L inl ℝ E ℝ
  let b := fderiv ℝ Y z (0, 1)
  let c := fderiv ℝ W z ∘L inl ℝ E ℝ
  let d := fderiv ℝ W z (0, 1)
  let v : E × ℝ := (-A.inverse b, 1)
  let K := fderiv ℝ R z v
  let L := fderiv ℝ logWidth (Y z, W z, R z, z.2)
  let scale := Real.exp (logWidth (Y z, W z, R z, z.2))
  have widthIdentity := completed_width_schur lowerDiff widthDiff recordDiff amplitudeDiff
    logDiff lowerInverse exactWidth
  change fderiv ℝ W z v * (1 - W z * L (0, 1, 0, 0)) =
    deriv amplitude z.2 * scale + W z * L (0, 0, K, 1) at widthIdentity
  have split : ((0, 0, K, 1) : E × ℝ × G × ℝ) = (0, 0, 0, 1) + (0, 0, K, 0) := by simp
  have atPoint : W z = amplitude z.2 * scale := exactWidth.eq_of_nhds
  have factored : fderiv ℝ W z v * (1 - W z * L (0, 1, 0, 0)) =
      scale * (deriv amplitude z.2 + amplitude z.2 * L (0, 0, 0, 1) +
        amplitude z.2 * L (0, 0, K, 0)) := by
    rw [widthIdentity, split, map_add, atPoint]
    ring
  have positive : 0 < scale := Real.exp_pos _
  have lowerBound := (schur_width_lower_bound positive (abs_of_pos positive) feedback direct
    correction factored).2.2
  have scalarSchur : fderiv ℝ W z v = d - c (A.inverse b) :=
    scalar_schur_from_tangent A b _
  have nonzero : d - c (A.inverse b) ≠ 0 := by
    rw [← scalarSchur]
    exact abs_pos.mp ((by positivity : 0 < scale / 4).trans_le lowerBound)
  rw [physical_derivative_blocks lowerDiff widthDiff]
  exact ⟨(completedBlockJacobian_inverse lowerInverse nonzero).1, lowerBound⟩

/-- The reciprocal of the scalar width bound controls the entire completed
physical inverse, together with the lower inverse and the actual off-diagonal
blocks. Source lines `05-elimination.tex:374–381,927–929`. -/
theorem completed_physical_inverse_norm {Y : E × ℝ → E} {W : E × ℝ → ℝ} {z : E × ℝ} {width : ℝ}
    (lowerDiff : DifferentiableAt ℝ Y z) (widthDiff : DifferentiableAt ℝ W z)
    (lowerInverse : (fderiv ℝ Y z ∘L inl ℝ E ℝ).IsInvertible) (positive : 0 < width)
    (widthLower : width / 4 ≤ |fderiv ℝ W z
      (-(fderiv ℝ Y z ∘L inl ℝ E ℝ).inverse (fderiv ℝ Y z (0, 1)), 1)|) :
    let A := fderiv ℝ Y z ∘L inl ℝ E ℝ
    let b := fderiv ℝ Y z (0, 1)
    let c := fderiv ℝ W z ∘L inl ℝ E ℝ
    let parameterBound := 4 * width⁻¹ * (1 + ‖c‖ * ‖A.inverse‖)
    ‖(fderiv ℝ (fun x => (Y x, W x)) z).inverse‖ ≤
      max (‖A.inverse‖ * (1 + ‖b‖ * parameterBound)) parameterBound := by
  let A := fderiv ℝ Y z ∘L inl ℝ E ℝ
  let b := fderiv ℝ Y z (0, 1)
  let c := fderiv ℝ W z ∘L inl ℝ E ℝ
  let d := fderiv ℝ W z (0, 1)
  let schur := d - c (A.inverse b)
  have lower : width / 4 ≤ |schur| := by
    rw [show schur = fderiv ℝ W z (-A.inverse b, 1) from (scalar_schur_from_tangent A b _).symm]
    exact widthLower
  have positiveSchur : 0 < |schur| := (by positivity : 0 < width / 4).trans_le lower
  have reciprocal : |schur|⁻¹ ≤ 4 * width⁻¹ := calc
    _ ≤ (width / 4)⁻¹ := inv_anti₀ (by positivity) lower
    _ = _ := by field_simp
  have estimate := completedBlockJacobian_inverse_norm (b := b) (c := c) (d := d) lowerInverse
    (abs_pos.mp positiveSchur)
  have parameter : |schur|⁻¹ * (1 + ‖c‖ * ‖A.inverse‖) ≤ 4 * width⁻¹ * (1 + ‖c‖ * ‖A.inverse‖) :=
    mul_le_mul_of_nonneg_right reciprocal (by positivity)
  rw [physical_derivative_blocks lowerDiff widthDiff]
  exact estimate.trans (max_le_max (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left parameter (norm_nonneg _))) (norm_nonneg _)) parameter)

#print axioms completed_physical_inverse
#print axioms completed_physical_inverse_norm

end Hilbert16.CleanRoom
