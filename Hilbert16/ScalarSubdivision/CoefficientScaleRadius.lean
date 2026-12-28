import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableFiniteMaxima
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # The full coefficient balance scale and its algebraic bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def coefficientBalanceRadius {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.rpow |lower j / leading| (((m - j.val : ℕ) : ℝ)⁻¹)

def coefficientScaleRadius {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ) : ℝ :=
  nonnegativeMaximum m (coefficientBalanceRadius leading lower)

theorem coefficientBalanceRadius_nonneg {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (j : Fin m) : 0 ≤ coefficientBalanceRadius leading lower j :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem coefficientBalanceRadius_pow {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (j : Fin m) : coefficientBalanceRadius leading lower j ^ (m - j.val) = |lower j / leading| :=
  Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.ne_of_gt (Nat.sub_pos_of_lt j.isLt))

theorem coefficientScaleRadius_nonneg {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ) :
    0 ≤ coefficientScaleRadius leading lower := nonnegativeMaximum_nonneg _ _

theorem coefficientBalanceRadius_le_scale {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (j : Fin m) : coefficientBalanceRadius leading lower j ≤ coefficientScaleRadius leading lower :=
  le_nonnegativeMaximum _ _ j

theorem coefficientScaleRadius_eq_zero_iff {m : ℕ} {leading : ℝ} (hleading : leading ≠ 0)
    (lower : Fin m → ℝ) : coefficientScaleRadius leading lower = 0 ↔ ∀ j, lower j = 0 := by
  rw [coefficientScaleRadius, nonnegativeMaximum_eq_zero_iff _ _
    (coefficientBalanceRadius_nonneg leading lower)]
  constructor
  · intro h j
    have hp := coefficientBalanceRadius_pow leading lower j
    rw [h j, zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt j.isLt))] at hp
    exact (div_eq_zero_iff.mp (abs_eq_zero.mp hp.symm)).resolve_right hleading
  · intro h j
    unfold coefficientBalanceRadius
    rw [h j, zero_div, abs_zero]
    exact Real.zero_rpow (inv_ne_zero (by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt j.isLt)))

/-- A positive coefficient scale is attained by a genuine lower term.
Source: 09-subdivision.tex:423–431,497–505. -/
theorem coefficientScaleRadius_attained {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (hpos : 0 < coefficientScaleRadius leading lower) :
    ∃ j, coefficientBalanceRadius leading lower j = coefficientScaleRadius leading lower :=
  exists_eq_nonnegativeMaximum _ _ hpos

theorem coefficient_ratio_le_scale_pow {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    (j : Fin m) : |lower j / leading| ≤ coefficientScaleRadius leading lower ^ (m - j.val) := by
  rw [← coefficientBalanceRadius_pow leading lower j]
  exact pow_le_pow_left₀ (coefficientBalanceRadius_nonneg leading lower j)
    (coefficientBalanceRadius_le_scale leading lower j) _

theorem coefficientScaleRadius_common_factor {m : ℕ} (leading : ℝ) (lower : Fin m → ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    coefficientScaleRadius (h * leading) (fun j => h * lower j) =
      coefficientScaleRadius leading lower := by
  unfold coefficientScaleRadius
  congr 1
  funext j
  unfold coefficientBalanceRadius
  rw [mul_div_mul_left _ _ hh]

theorem coefficientScaleRadius_definable {n m : ℕ} {U : Set (Space n)}
    {leading : Space n → ℝ} {lower : Fin m → Space n → ℝ}
    (hleading : GloballySubanalyticOn U leading)
    (hlower : ∀ j, GloballySubanalyticOn U (lower j)) :
    GloballySubanalyticOn U (fun q => coefficientScaleRadius (leading q) (fun j => lower j q)) := by
  apply globallySubanalyticOn_nonnegativeMaximum (globallySubanalyticOn_domain hleading)
  intro j
  exact globallySubanalyticOn_rpow_inv_nat (m - j.val)
    (Nat.ne_of_gt (Nat.sub_pos_of_lt j.isLt))
    (globallySubanalyticOn_abs (globallySubanalyticOn_div (hlower j) hleading))
    (fun _ _ => abs_nonneg _)

#print axioms coefficientBalanceRadius_pow
#print axioms coefficientScaleRadius_eq_zero_iff
#print axioms coefficientScaleRadius_attained
#print axioms coefficient_ratio_le_scale_pow
#print axioms coefficientScaleRadius_common_factor
#print axioms coefficientScaleRadius_definable

end Hilbert16.ScalarSubdivision
