import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.RationalAnalytic
/-! # Exact positive-scale normalization of rational state fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def centerNormalizedPolynomial (D P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((D.eval 0)⁻¹) * P

def rationalCoefficientScale (M : ℕ) (N D : Polynomial ℝ) : ℝ :=
  polynomialCoefficientScale M (centerNormalizedPolynomial D N)

def normalizedRationalNumerator (M : ℕ) (N D : Polynomial ℝ) : Polynomial ℝ :=
  coefficientNormalizedPolynomial M (centerNormalizedPolynomial D N)

def normalizedRationalDenominator (D : Polynomial ℝ) : Polynomial ℝ :=
  centerNormalizedPolynomial D D

theorem normalizedRationalNumerator_degree (M : ℕ) (N D : Polynomial ℝ) :
    (normalizedRationalNumerator M N D).natDegree ≤ N.natDegree :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_C_mul_le _ _)

theorem normalizedRationalDenominator_degree (D : Polynomial ℝ) :
    (normalizedRationalDenominator D).natDegree ≤ D.natDegree :=
  Polynomial.natDegree_C_mul_le _ _

theorem centerNormalizedPolynomial_nonzero (N D : Polynomial ℝ)
    (hN : N ≠ 0) (hD : D.eval 0 ≠ 0) : centerNormalizedPolynomial D N ≠ 0 := by
  apply mul_ne_zero ?_ hN
  simpa only [ne_eq, Polynomial.C_eq_zero] using inv_ne_zero hD

theorem rationalCoefficientScale_positive {M : ℕ} (N D : Polynomial ℝ)
    (hdegree : N.natDegree ≤ M) (hN : N ≠ 0) (hD : D.eval 0 ≠ 0) :
    0 < rationalCoefficientScale M N D :=
  polynomialCoefficientScale_positive _ ((Polynomial.natDegree_C_mul_le _ _).trans hdegree)
    (centerNormalizedPolynomial_nonzero N D hN hD)

theorem normalizedRationalDenominator_center (D : Polynomial ℝ) (hD : D.eval 0 ≠ 0) :
    (normalizedRationalDenominator D).eval 0 = 1 := by
  simp only [normalizedRationalDenominator, centerNormalizedPolynomial,
    Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ hD

theorem normalizedRationalNumerator_scale {M : ℕ} (N D : Polynomial ℝ)
    (hdegree : N.natDegree ≤ M) (hN : N ≠ 0) (hD : D.eval 0 ≠ 0) :
    polynomialCoefficientScale M (normalizedRationalNumerator M N D) = 1 :=
  coefficientNormalizedPolynomial_scale _ ((Polynomial.natDegree_C_mul_le _ _).trans hdegree)
    (centerNormalizedPolynomial_nonzero N D hN hD)

theorem complexRational_C_mul_numerator (N D : Polynomial ℝ) (c : ℝ) (z : ℂ) :
    complexRational (Polynomial.C c * N) D z = (c : ℂ) * complexRational N D z := by
  simp only [complexRational, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  change (c : ℂ) * _ / _ = (c : ℂ) * (_ / _)
  ring

theorem complexRational_C_mul_common (N D : Polynomial ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    complexRational (Polynomial.C c * N) (Polynomial.C c * D) z = complexRational N D z := by
  simp only [complexRational, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  apply mul_div_mul_left
  change (c : ℂ) ≠ 0
  exact_mod_cast hc

/-- The positive coefficient scale is retained exactly, including the
sign of the original denominator at the disk center.
Source: 09-subdivision.tex:326–340. -/
theorem rationalCoefficientNormalization_identity {M : ℕ} (N D : Polynomial ℝ)
    (hdegree : N.natDegree ≤ M) (hN : N ≠ 0) (hD : D.eval 0 ≠ 0) (z : ℂ) :
    complexRational N D z = (rationalCoefficientScale M N D : ℂ) *
      complexRational (normalizedRationalNumerator M N D) (normalizedRationalDenominator D) z := by
  let L := rationalCoefficientScale M N D
  have hL : (L : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (rationalCoefficientScale_positive N D hdegree hN hD)
  change complexRational N D z = (L : ℂ) *
    complexRational (Polynomial.C L⁻¹ * (Polynomial.C ((D.eval 0)⁻¹) * N))
      (Polynomial.C ((D.eval 0)⁻¹) * D) z
  rw [complexRational_C_mul_numerator, complexRational_C_mul_common N D (inv_ne_zero hD),
    Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

theorem centerNormalizedPolynomial_definable {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) {N D : Space n → Polynomial ℝ}
    (hN : DefinablePolynomialFamily B N) (hD : DefinablePolynomialFamily B D) :
    DefinablePolynomialFamily B (fun v => centerNormalizedPolynomial (D v) (N v)) := by
  have hzero : GloballySubanalyticOn B (fun v => (D v).eval 0) := by
    simpa only [← Polynomial.coeff_zero_eq_eval_zero] using hD 0
  exact (DefinablePolynomialFamily.C hB (globallySubanalyticOn_inv hzero)).mul hB hN

theorem rationalCoefficientScale_definable {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) {N D : Space n → Polynomial ℝ}
    (hN : DefinablePolynomialFamily B N) (hD : DefinablePolynomialFamily B D) (M : ℕ) :
    GloballySubanalyticOn B (fun v => rationalCoefficientScale M (N v) (D v)) :=
  polynomialCoefficientScale_definable hB (centerNormalizedPolynomial_definable hB hN hD) M

theorem normalizedRationalNumerator_definable {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) {N D : Space n → Polynomial ℝ}
    (hN : DefinablePolynomialFamily B N) (hD : DefinablePolynomialFamily B D) (M : ℕ) :
    DefinablePolynomialFamily B (fun v => normalizedRationalNumerator M (N v) (D v)) :=
  coefficientNormalizedPolynomial_definable hB (centerNormalizedPolynomial_definable hB hN hD) M

#print axioms rationalCoefficientNormalization_identity
#print axioms normalizedRationalNumerator_scale
#print axioms rationalCoefficientScale_definable

end Hilbert16.ScalarSubdivision
