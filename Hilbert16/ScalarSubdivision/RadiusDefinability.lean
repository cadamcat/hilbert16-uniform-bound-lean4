import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.RadiusList
/-! # Definable pole moduli, directions and coefficient balance radii -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalyticOn_complex_norm {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℂ} (hre : GloballySubanalyticOn B (fun x => (f x).re))
    (him : GloballySubanalyticOn B (fun x => (f x).im)) :
    GloballySubanalyticOn B (fun x => ‖f x‖) := by
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hre)
    ![(fun x => (f x).re), (fun x => (f x).im)]
    (fun j => by fin_cases j <;> assumption)
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
  simp only [map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  have hroot := globallySubanalyticOn_sqrt h (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  simpa only [Complex.norm_def, Complex.normSq_apply, pow_two] using hroot

theorem globallySubanalyticOn_balanceRadius {n N : ℕ} {B : Set (Space n)}
    (f : Fin (N + 1) → Space n → ℝ) (hf : ∀ i, GloballySubanalyticOn B (f i))
    (l r : Fin (N + 1)) (hlr : l < r) :
    GloballySubanalyticOn B (fun x => balanceRadius (fun i => f i x) (l, r)) := by
  have hratio := globallySubanalyticOn_abs (globallySubanalyticOn_div (hf l) (hf r))
  have h := globallySubanalyticOn_rpow_inv_nat (r.val - l.val)
    (Nat.ne_of_gt (Nat.sub_pos_of_lt hlr)) hratio (fun _ _ => abs_nonneg _)
  have he : (balanceExponent (l, r) : ℝ) = ((r.val - l.val : ℕ) : ℝ)⁻¹ := by
    simp only [balanceExponent, one_div, Rat.cast_inv, Rat.cast_sub,
      Rat.cast_natCast, Nat.cast_sub (Nat.le_of_lt hlr)]
  simpa only [balanceRadius, he] using h

theorem globallySubanalyticOn_pole_directions {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℂ} (hre : GloballySubanalyticOn B (fun x => (f x).re))
    (him : GloballySubanalyticOn B (fun x => (f x).im)) :
    GloballySubanalyticOn B (fun x => (f x).re / ‖f x‖) ∧
      GloballySubanalyticOn B (fun x => (f x).im / ‖f x‖) := by
  have hnorm := globallySubanalyticOn_complex_norm hre him
  exact ⟨globallySubanalyticOn_div hre hnorm, globallySubanalyticOn_div him hnorm⟩

theorem normalized_pole_norm (z : ℂ) (hz : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

#print axioms globallySubanalyticOn_complex_norm
#print axioms globallySubanalyticOn_balanceRadius
#print axioms globallySubanalyticOn_pole_directions

end Hilbert16.ScalarSubdivision
