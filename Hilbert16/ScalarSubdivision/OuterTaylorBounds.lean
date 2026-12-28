import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.OuterTaylorFields
/-! # Uniform outer monomial correction bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem outer_coefficient_ratio_bound {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    {z : ℂ} (hz : z ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρone : ρ ≤ 1)
    (hscale : coefficientScaleRadius leading lower ≤ ρ * ‖z‖) (j : Fin m) :
    ‖(lower j / leading : ℝ) / z ^ (m - j.val)‖ ≤ ρ := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hratio : coefficientScaleRadius leading lower / ‖z‖ ≤ ρ :=
    (div_le_iff₀ hnz).mpr hscale
  have hpower : (coefficientScaleRadius leading lower / ‖z‖) ^ (m - j.val) ≤ ρ := by
    apply (pow_le_pow_left₀ (div_nonneg (coefficientScaleRadius_nonneg _ _)
      (norm_nonneg _)) hratio _).trans
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt j.isLt))
    rw [hk, pow_succ]
    exact mul_le_of_le_one_left hρ (pow_le_one₀ hρ hρone)
  calc
    _ = |lower j / leading| / ‖z‖ ^ (m - j.val) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    _ ≤ coefficientScaleRadius leading lower ^ (m - j.val) / ‖z‖ ^ (m - j.val) :=
      div_le_div_of_nonneg_right (coefficient_ratio_le_scale_pow leading lower j)
        (pow_nonneg (norm_nonneg _) _)
    _ = (coefficientScaleRadius leading lower / ‖z‖) ^ (m - j.val) := (div_pow _ _ _).symm
    _ ≤ ρ := hpower

/-- The outer error is small as the balance scale divided by the state
and the state itself become small. Source: 09-subdivision.tex:472–477. -/
theorem outerTaylorCorrection_bound {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (H : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) {ρ M : ℝ}
    (hρ : 0 ≤ ρ) (hρone : ρ ≤ 1)
    (hscale : coefficientScaleRadius leading lower ≤ ρ * ‖z‖) (hH : ‖H z‖ ≤ M) :
    ‖outerTaylorCorrection leading lower H z‖ ≤ (m : ℝ) * ρ + ‖z‖ * M := by
  unfold outerTaylorCorrection
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum (fun j _ => outer_coefficient_ratio_bound
      leading lower hz hρ hρone hscale j)).trans_eq (by simp)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hH (norm_nonneg _)

theorem outerTaylorCorrection_nonzero {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (H : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) {ρ M : ℝ}
    (hρ : 0 ≤ ρ) (hρone : ρ ≤ 1)
    (hscale : coefficientScaleRadius leading lower ≤ ρ * ‖z‖) (hH : ‖H z‖ ≤ M)
    (hsmall : (m : ℝ) * ρ + ‖z‖ * M < 1) :
    1 + outerTaylorCorrection leading lower H z ≠ 0 := by
  have hb := (outerTaylorCorrection_bound leading lower H hz hρ hρone hscale hH).trans_lt hsmall
  intro hzero
  have heq : outerTaylorCorrection leading lower H z = -1 := by linear_combination hzero
  rw [heq, norm_neg, norm_one] at hb
  exact (lt_irrefl (1 : ℝ)) hb

#print axioms outer_coefficient_ratio_bound
#print axioms outerTaylorCorrection_bound
#print axioms outerTaylorCorrection_nonzero

end Hilbert16.ScalarSubdivision
