import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Reciprocal factors with small logarithmic derivatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem reciprocal_one_sub_norm_bound (w : ℂ) {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (hw : ‖w‖ ≤ δ) :
    1 - w ≠ 0 ∧ ‖(1 - w)⁻¹‖ ≤ 2 := by
  have hlower : 1 - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) w
  have hnormpos : 0 < ‖(1 : ℂ) - w‖ := by linarith
  refine ⟨norm_pos_iff.mp hnormpos, ?_⟩
  rw [norm_inv]
  exact (inv_le_comm₀ hnormpos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)

/-- Taking a reciprocal preserves the order of smallness of a factor
correction and its actual logarithmic state derivative.
Source: 09-subdivision.tex:223–254. -/
theorem reciprocal_correction_bounds (f : ℂ → ℂ) (u : ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2) (hf : DifferentiableAt ℂ f u)
    (hvalue : ‖f u‖ ≤ δ) (hlog : ‖u * deriv f u‖ ≤ δ) :
    DifferentiableAt ℂ (fun z => (1 - f z)⁻¹) u ∧
      1 - f u ≠ 0 ∧ ‖(1 - f u)⁻¹‖ ≤ 2 ∧
      ‖(1 - f u)⁻¹ - 1‖ ≤ 2 * δ ∧
      ‖u * deriv (fun z => (1 - f z)⁻¹) u‖ ≤ 4 * δ := by
  obtain ⟨hne, hnorm⟩ := reciprocal_one_sub_norm_bound (f u) hsmall hvalue
  have hd : HasDerivAt (fun z : ℂ => (1 - f z)⁻¹)
      (- -deriv f u / (1 - f u) ^ 2) u := (hf.hasDerivAt.const_sub 1).inv hne
  refine ⟨hd.differentiableAt, hne, hnorm, ?_, ?_⟩
  · have heq : (1 - f u)⁻¹ - 1 = f u * (1 - f u)⁻¹ := by
      field_simp
      <;> ring
    rw [heq, norm_mul]
    exact (mul_le_mul hvalue hnorm (norm_nonneg _) hδ).trans_eq (by ring)
  · have heq : u * deriv (fun z => (1 - f z)⁻¹) u =
        (u * deriv f u) * ((1 - f u)⁻¹) ^ 2 := by
      rw [hd.deriv]
      simp only [neg_neg, div_eq_mul_inv, inv_pow]
      ring
    rw [heq, norm_mul, norm_pow]
    have hsq : ‖(1 - f u)⁻¹‖ ^ 2 ≤ (4 : ℝ) := by
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by norm_num)
    exact (mul_le_mul hlog hsq (by positivity) hδ).trans_eq (by ring)

#print axioms reciprocal_one_sub_norm_bound
#print axioms reciprocal_correction_bounds

end Hilbert16.ScalarSubdivision
