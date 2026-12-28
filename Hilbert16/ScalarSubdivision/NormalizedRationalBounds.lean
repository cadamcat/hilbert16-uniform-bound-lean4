import Hilbert16.ScalarSubdivision.ComplexProductBounds
import Hilbert16.ScalarSubdivision.FiniteCoefficientPolynomials
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.ReciprocalCorrections
/-! # Uniform upper bounds on normalized rational fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem normalized_polynomial_eval_bound (M : ℕ) (P : Polynomial ℝ) (R : ℝ)
    (hdegree : P.natDegree ≤ M) (hscale : polynomialCoefficientScale M P = 1)
    (z : ℂ) (hz : ‖z‖ ≤ 2 * R) :
    ‖P.eval₂ Complex.ofRealHom z‖ ≤ max 1 (2 * R) ^ M := by
  classical
  have heval : P.eval₂ Complex.ofRealHom z =
      ∑ k : Fin (M + 1), (P.coeff k.val : ℂ) * z ^ k.val := by
    conv_lhs => rw [← finiteCoefficientPolynomial_reconstruct P hdegree]
    simp only [finiteCoefficientPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
    rfl
  have hpower (k : Fin (M + 1)) : ‖z‖ ^ k.val ≤ max 1 (2 * R) ^ M :=
    (pow_le_pow_left₀ (norm_nonneg z) (hz.trans (le_max_right _ _)) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ k.isLt))
  rw [heval]
  calc
    ‖∑ k : Fin (M + 1), (P.coeff k.val : ℂ) * z ^ k.val‖ ≤
        ∑ k : Fin (M + 1), ‖(P.coeff k.val : ℂ) * z ^ k.val‖ := norm_sum_le _ _
    _ = ∑ k : Fin (M + 1), |P.coeff k.val| * ‖z‖ ^ k.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin (M + 1), |P.coeff k.val| * max 1 (2 * R) ^ M :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hpower k) (abs_nonneg _))
    _ = max 1 (2 * R) ^ M := by
      rw [← Finset.sum_mul]
      change polynomialCoefficientScale M P * max 1 (2 * R) ^ M = _
      rw [hscale, one_mul]

/-- Bounded inverse poles leave a fixed disk margin and bound the
reciprocal denominator, uniformly including all degree degeneracies.
Source: 09-subdivision.tex:326–340. -/
theorem normalized_rational_upper_bound : NormalizedRationalUpperBoundStatement := by
  intro M q P u R B hR hB hroom hdegree hscale hu z hz
  have hsmall (k : Fin q) : ‖u k * z‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul (hu k) hz (norm_nonneg _) hB).trans (by nlinarith)
  have hfactor (k : Fin q) := reciprocal_one_sub_norm_bound (u k * z) le_rfl (hsmall k)
  have hden : (inversePolePolynomial u).eval z ≠ 0 := by
    rw [inversePolePolynomial_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => (hfactor k).1)
  have hrec : ‖((inversePolePolynomial u).eval z)⁻¹‖ ≤ (2 : ℝ) ^ q := by
    rw [inversePolePolynomial_eval, ← Finset.prod_inv_distrib]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      norm_complex_prod_le_two_pow Finset.univ (fun k => (1 - u k * z)⁻¹)
        (fun k _ => (hfactor k).2)
  refine ⟨hden, ?_⟩
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul (normalized_polynomial_eval_bound M P R hdegree hscale z hz) hrec
    (norm_nonneg _) (by positivity)

#print axioms normalized_polynomial_eval_bound
#print axioms normalized_rational_upper_bound

end Hilbert16.ScalarSubdivision
