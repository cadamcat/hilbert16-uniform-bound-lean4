import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
/-! # Constant coefficient dominance at a large balance radius -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

/-- If the positive lower coefficient radii lie below the cutoff, a
balance radius above it is attained by the constant coefficient.
Source: 09-subdivision.tex:454–465. -/
theorem coefficientScaleRadius_constant_attained {n : ℕ} (leading : ℝ)
    (lower : Fin (n + 1) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hlarge : δ ≤ coefficientScaleRadius leading lower)
    (hpositive : ∀ j : Fin (n + 1), j ≠ 0 → coefficientBalanceRadius leading lower j < δ) :
    coefficientBalanceRadius leading lower 0 = coefficientScaleRadius leading lower := by
  obtain ⟨j, hj⟩ := coefficientScaleRadius_attained leading lower (hδ.trans_le hlarge)
  by_cases hjzero : j = 0
  · simpa only [hjzero] using hj
  · exact False.elim ((not_lt_of_ge hlarge) (hj ▸ hpositive j hjzero))

theorem coefficientScaleRadius_constant_pow {n : ℕ} (leading : ℝ)
    (lower : Fin (n + 1) → ℝ)
    (hconstant : coefficientBalanceRadius leading lower 0 = coefficientScaleRadius leading lower) :
    coefficientScaleRadius leading lower ^ (n + 1) = |lower 0 / leading| := by
  have h := coefficientBalanceRadius_pow leading lower 0
  simpa only [hconstant, Fin.val_zero, Nat.sub_zero] using h

theorem coefficientScaleRadius_constant_ne_zero {n : ℕ} (leading : ℝ)
    (lower : Fin (n + 1) → ℝ) (hscale : 0 < coefficientScaleRadius leading lower)
    (hconstant : coefficientBalanceRadius leading lower 0 = coefficientScaleRadius leading lower) :
    lower 0 ≠ 0 := by
  have hpos := pow_pos hscale (n + 1)
  rw [coefficientScaleRadius_constant_pow leading lower hconstant] at hpos
  intro hzero
  rw [hzero, zero_div, abs_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- The constant coefficient bounds every lower coefficient after
weighting by the full balance radius. Source: 09-subdivision.tex:454–465. -/
theorem coefficientScaleRadius_constant_weights {n : ℕ} {leading : ℝ}
    (hleading : leading ≠ 0) (lower : Fin (n + 1) → ℝ)
    (hscale : 0 < coefficientScaleRadius leading lower)
    (hconstant : coefficientBalanceRadius leading lower 0 = coefficientScaleRadius leading lower)
    (j : Fin (n + 1)) :
    |lower j / lower 0| * coefficientScaleRadius leading lower ^ j.val ≤ 1 := by
  let S := coefficientScaleRadius leading lower
  have hc := coefficientScaleRadius_constant_ne_zero leading lower hscale hconstant
  have hpow : S ^ (n + 1) = |lower 0 / leading| :=
    coefficientScaleRadius_constant_pow leading lower hconstant
  have hcoeff := mul_le_mul_of_nonneg_right (coefficient_ratio_le_scale_pow leading lower j)
    (pow_nonneg hscale.le j.val)
  have hsplit : S ^ (n + 1 - j.val) * S ^ j.val = S ^ (n + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt j.isLt)]
  change |lower j / leading| * S ^ j.val ≤ S ^ (n + 1 - j.val) * S ^ j.val at hcoeff
  rw [hsplit] at hcoeff
  have hratio : |lower j / lower 0| * |lower 0 / leading| = |lower j / leading| := by
    rw [← abs_mul]
    congr 1
    field_simp
  apply (mul_le_mul_iff_left₀ (pow_pos hscale (n + 1))).mp
  calc
    (|lower j / lower 0| * S ^ j.val) * S ^ (n + 1) =
        (|lower j / lower 0| * |lower 0 / leading|) * S ^ j.val := by rw [hpow]; ring
    _ = |lower j / leading| * S ^ j.val := by rw [hratio]
    _ ≤ S ^ (n + 1) := hcoeff
    _ = 1 * S ^ (n + 1) := (one_mul _).symm

theorem coefficientScaleRadius_leading_constant_weight {n : ℕ} {leading : ℝ}
    (hleading : leading ≠ 0) (lower : Fin (n + 1) → ℝ)
    (hscale : 0 < coefficientScaleRadius leading lower)
    (hconstant : coefficientBalanceRadius leading lower 0 = coefficientScaleRadius leading lower) :
    |leading / lower 0| * coefficientScaleRadius leading lower ^ (n + 1) = 1 := by
  have hc := coefficientScaleRadius_constant_ne_zero leading lower hscale hconstant
  rw [coefficientScaleRadius_constant_pow leading lower hconstant, ← abs_mul]
  have heq : leading / lower 0 * (lower 0 / leading) = 1 := by field_simp
  rw [heq, abs_one]

#print axioms coefficientScaleRadius_constant_attained
#print axioms coefficientScaleRadius_constant_pow
#print axioms coefficientScaleRadius_constant_ne_zero
#print axioms coefficientScaleRadius_constant_weights
#print axioms coefficientScaleRadius_leading_constant_weight

end Hilbert16.ScalarSubdivision
