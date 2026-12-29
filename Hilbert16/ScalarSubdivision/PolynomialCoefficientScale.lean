import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.ZeroNumerator
/-! # Positive finite coefficient scales for polynomial normalization -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def polynomialCoefficientScale (M : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ k : Fin (M + 1), |P.coeff k.val|

theorem abs_coeff_le_polynomialCoefficientScale (M : ℕ) (P : Polynomial ℝ) (k : Fin (M + 1)) :
    |P.coeff k.val| ≤ polynomialCoefficientScale M P := by
  unfold polynomialCoefficientScale
  exact Finset.single_le_sum (fun l _ => abs_nonneg (P.coeff l.val)) (Finset.mem_univ k)

theorem polynomialCoefficientScale_positive {M : ℕ} (P : Polynomial ℝ)
    (hdegree : P.natDegree ≤ M) (hP : P ≠ 0) : 0 < polynomialCoefficientScale M P := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Fin (M + 1), P.coeff k.val ≠ 0 := by
    by_contra! hz
    exact hP (polynomial_zero_of_bounded_coefficients P hdegree hz)
  exact (abs_pos.mpr hk).trans_le (abs_coeff_le_polynomialCoefficientScale M P k)

theorem polynomialCoefficientScale_C_mul (M : ℕ) (P : Polynomial ℝ) (c : ℝ) :
    polynomialCoefficientScale M (Polynomial.C c * P) = |c| * polynomialCoefficientScale M P := by
  simp only [polynomialCoefficientScale, Polynomial.coeff_C_mul, abs_mul, Finset.mul_sum]

def coefficientNormalizedPolynomial (M : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (polynomialCoefficientScale M P)⁻¹ * P

theorem coefficientNormalizedPolynomial_scale {M : ℕ} (P : Polynomial ℝ)
    (hdegree : P.natDegree ≤ M) (hP : P ≠ 0) :
    polynomialCoefficientScale M (coefficientNormalizedPolynomial M P) = 1 := by
  rw [coefficientNormalizedPolynomial, polynomialCoefficientScale_C_mul, abs_inv,
    abs_of_pos (polynomialCoefficientScale_positive P hdegree hP)]
  exact inv_mul_cancel₀ (ne_of_gt (polynomialCoefficientScale_positive P hdegree hP))

theorem polynomialCoefficientScale_definable {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) {P : Space n → Polynomial ℝ}
    (hP : DefinablePolynomialFamily B P) (M : ℕ) :
    GloballySubanalyticOn B (fun v => polynomialCoefficientScale M (P v)) :=
  globallySubanalyticOn_finset_sum hB Finset.univ (fun k v => |(P v).coeff (k : Fin (M + 1)).val|)
    (fun k _ => globallySubanalyticOn_abs (hP k.val))

theorem coefficientNormalizedPolynomial_definable {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) {P : Space n → Polynomial ℝ}
    (hP : DefinablePolynomialFamily B P) (M : ℕ) :
    DefinablePolynomialFamily B (fun v => coefficientNormalizedPolynomial M (P v)) :=
  (DefinablePolynomialFamily.C hB
    (globallySubanalyticOn_inv (polynomialCoefficientScale_definable hB hP M))).mul hB hP

end Hilbert16.ScalarSubdivision
