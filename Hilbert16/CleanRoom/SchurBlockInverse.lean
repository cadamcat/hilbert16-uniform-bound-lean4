import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.LinearCombination
/-! # Inverting the completed lower and transverse blocks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Assemble the completed physical derivative from its lower and
transverse columns. Source: `05-elimination.tex:375–381`. -/
def completedBlockJacobian (A : E →L[ℝ] E) (b : E) (c : E →L[ℝ] ℝ) (d : ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) :=
  (A ∘L fst ℝ E ℝ + toSpanSingleton ℝ b ∘L snd ℝ E ℝ).prod
    (c ∘L fst ℝ E ℝ + d • snd ℝ E ℝ)

/-- The inverse of the completed physical derivative uses the lower
inverse and the reciprocal of the scalar Schur complement.
Source: `05-elimination.tex:375–381,927–929`. -/
theorem completedBlockJacobian_inverse {A : E →L[ℝ] E} {b : E} {c : E →L[ℝ] ℝ} {d : ℝ}
    (lower : A.IsInvertible) (nonzero : d - c (A.inverse b) ≠ 0) :
    let J := completedBlockJacobian A b c d
    J.IsInvertible ∧ ∀ z,
      let u := (d - c (A.inverse b))⁻¹ * (z.2 - c (A.inverse z.1))
      J.inverse z = (A.inverse (z.1 - u • b), u) := by
  let J := completedBlockJacobian A b c d
  let schur := d - c (A.inverse b)
  let parameter := schur⁻¹ • (snd ℝ E ℝ - c ∘L (A.inverse ∘L fst ℝ E ℝ))
  let lowerInput := A.inverse ∘L (fst ℝ E ℝ - toSpanSingleton ℝ b ∘L parameter)
  let K := lowerInput.prod parameter
  have forward (z : E × ℝ) : J z = (A z.1 + z.2 • b, c z.1 + d * z.2) := by
    simp [J, completedBlockJacobian, comp_apply, toSpanSingleton_apply, smul_eq_mul]
  have backward (z : E × ℝ) :
      K z = (A.inverse (z.1 - parameter z • b), parameter z) := by
    simp [K, lowerInput, comp_apply, toSpanSingleton_apply]
  have multiplier (z : E × ℝ) :
      parameter z = schur⁻¹ * (z.2 - c (A.inverse z.1)) := by
    simp [parameter, comp_apply, smul_eq_mul]
  have solves (z : E × ℝ) :
      schur * parameter z = z.2 - c (A.inverse z.1) := by
    have nonzeroSchur : schur ≠ 0 := nonzero
    rw [multiplier, ← mul_assoc, mul_inv_cancel₀ nonzeroSchur, one_mul]
  have right : J ∘L K = .id ℝ (E × ℝ) := by
    apply ContinuousLinearMap.ext
    intro z
    change J (K z) = z
    rw [backward, forward]
    apply Prod.ext
    · simp [lower.self_apply_inverse]
    · simp only [map_sub, map_smul, smul_eq_mul]
      have h := solves z
      dsimp only [schur] at h
      linear_combination h
  have left : K ∘L J = .id ℝ (E × ℝ) := by
    apply ContinuousLinearMap.ext
    intro z
    change K (J z) = z
    have parameterAt : parameter (J z) = z.2 := by
      apply mul_left_cancel₀ nonzero
      change schur * parameter (J z) = schur * z.2
      rw [solves, forward]
      simp only [map_add, map_smul, lower.inverse_apply_self, smul_eq_mul]
      dsimp only [schur]
      ring
    rw [backward, parameterAt, forward]
    simp [lower.inverse_apply_self]
  refine ⟨IsInvertible.of_inverse right left, fun z => ?_⟩
  have inverse : J.inverse = K := inverse_eq right left
  change J.inverse z = (A.inverse (z.1 - (schur⁻¹ * (z.2 - c (A.inverse z.1))) • b),
    schur⁻¹ * (z.2 - c (A.inverse z.1)))
  rw [inverse, backward, multiplier]

/-- The two components of the inverse are bounded by the lower
inverse, the off-diagonal blocks and the reciprocal Schur bound.
Source: `05-elimination.tex:374–381,927–929`. -/
theorem completedBlockJacobian_inverse_norm {A : E →L[ℝ] E} {b : E}
    {c : E →L[ℝ] ℝ} {d : ℝ} (lower : A.IsInvertible)
    (nonzero : d - c (A.inverse b) ≠ 0) :
    let parameterBound := |d - c (A.inverse b)|⁻¹ * (1 + ‖c‖ * ‖A.inverse‖)
    ‖(completedBlockJacobian A b c d).inverse‖ ≤
      max (‖A.inverse‖ * (1 + ‖b‖ * parameterBound)) parameterBound := by
  let schur := d - c (A.inverse b)
  let parameterBound := |schur|⁻¹ * (1 + ‖c‖ * ‖A.inverse‖)
  let lowerBound := ‖A.inverse‖ * (1 + ‖b‖ * parameterBound)
  change ‖(completedBlockJacobian A b c d).inverse‖ ≤ max lowerBound parameterBound
  have parameterNonneg : 0 ≤ parameterBound := by
    dsimp only [parameterBound]
    positivity
  refine opNorm_le_bound _ ((by positivity : 0 ≤ lowerBound).trans (le_max_left _ _)) ?_
  intro z
  let u := schur⁻¹ * (z.2 - c (A.inverse z.1))
  have firstBound : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have secondBound : |z.2| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact le_max_right _ _
  have widthRowBound : |c (A.inverse z.1)| ≤ ‖c‖ * (‖A.inverse‖ * ‖z‖) := by
    rw [← Real.norm_eq_abs]
    exact (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((A.inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_left firstBound (norm_nonneg _)))
      (norm_nonneg _))
  have parameterEstimate : |u| ≤ parameterBound * ‖z‖ := by
    calc
      |u| = |schur|⁻¹ * |z.2 - c (A.inverse z.1)| := by
        simp [u, abs_mul, abs_inv]
      _ ≤ |schur|⁻¹ * (‖z‖ + ‖c‖ * (‖A.inverse‖ * ‖z‖)) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add secondBound widthRowBound))
          (inv_nonneg.mpr (abs_nonneg schur))
      _ = parameterBound * ‖z‖ := by
        dsimp only [parameterBound]
        ring
  have lowerEstimate : ‖A.inverse (z.1 - u • b)‖ ≤ lowerBound * ‖z‖ := by
    calc
      ‖A.inverse (z.1 - u • b)‖ ≤ ‖A.inverse‖ * ‖z.1 - u • b‖ := A.inverse.le_opNorm _
      _ ≤ ‖A.inverse‖ * (‖z‖ + (parameterBound * ‖z‖) * ‖b‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add firstBound ?_))
          (norm_nonneg _)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right parameterEstimate (norm_nonneg _)
      _ = lowerBound * ‖z‖ := by
        dsimp only [lowerBound]
        ring
  rw [(completedBlockJacobian_inverse lower nonzero).2 z]
  change ‖(A.inverse (z.1 - u • b), u)‖ ≤ max lowerBound parameterBound * ‖z‖
  rw [Prod.norm_def, Real.norm_eq_abs, max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact max_le_max lowerEstimate parameterEstimate

#print axioms completedBlockJacobian_inverse
#print axioms completedBlockJacobian_inverse_norm

end Hilbert16.CleanRoom
