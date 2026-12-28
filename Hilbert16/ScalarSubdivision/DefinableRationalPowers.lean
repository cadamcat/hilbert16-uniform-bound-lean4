import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Definability of rational powers on nonnegative bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}

theorem globallySubanalyticOn_pow (hf : GloballySubanalyticOn B f) (m : ℕ) :
    GloballySubanalyticOn B (fun x => f x ^ m) := by
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hf)
    (fun _ : Fin 1 => f) (fun _ => hf) (MvPolynomial.X 0 ^ m)
  simpa only [map_pow, MvPolynomial.eval_X] using h

theorem globallySubanalyticOn_zpow (hf : GloballySubanalyticOn B f) (m : ℤ) :
    GloballySubanalyticOn B (fun x => f x ^ m) := by
  cases m with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using globallySubanalyticOn_pow hf m
  | negSucc m =>
    simpa only [zpow_negSucc] using globallySubanalyticOn_inv (globallySubanalyticOn_pow hf (m + 1))

/-- Rational powers are definable on nonnegative bases, with the actual
real-power convention at zero. -/
theorem globallySubanalyticOn_rpow_rat (hf : GloballySubanalyticOn B f)
    (hnonneg : ∀ x ∈ B, 0 ≤ f x) (r : ℚ) :
    GloballySubanalyticOn B (fun x => Real.rpow (f x) (r : ℝ)) := by
  have hroot := globallySubanalyticOn_rpow_inv_nat r.den (Nat.ne_of_gt r.den_pos) hf hnonneg
  have h := globallySubanalyticOn_zpow hroot r.num
  have heq (x : Space n) (hx : x ∈ B) :
      Real.rpow (f x) ((r.den : ℝ)⁻¹) ^ r.num = Real.rpow (f x) (r : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul_intCast (hnonneg x hx)]
    congr 1
    rw [Rat.cast_def, div_eq_mul_inv, mul_comm]
  unfold GloballySubanalyticOn at h ⊢
  convert h using 1
  ext z
  exact and_congr_right (fun hz => by dsimp only; rw [heq (Fin.init z) hz])

#print axioms globallySubanalyticOn_zpow
#print axioms globallySubanalyticOn_rpow_rat

end Hilbert16.ScalarSubdivision
