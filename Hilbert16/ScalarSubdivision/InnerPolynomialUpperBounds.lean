import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.InnerTaylorIdentity
/-! # Uniform upper bounds for normalized inner polynomials -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def innerPolynomialUpperBound (n : ℕ) (D R : ℝ) : ℝ :=
  R ^ (n + 1) + ∑ j : Fin (n + 1), D * R ^ j.val

theorem innerPolynomialUpperBound_positive (n : ℕ) {D R : ℝ}
    (hD : 0 ≤ D) (hR : 0 < R) : 0 < innerPolynomialUpperBound n D R := by
  have hsum : 0 ≤ ∑ j : Fin (n + 1), D * R ^ j.val :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg hD (pow_nonneg hR.le _))
  exact add_pos_of_pos_of_nonneg (pow_pos hR _) hsum

/-- Bounded coefficients give an explicit bound on every specified
larger state disk. Source: 09-subdivision.tex:487–510. -/
theorem innerMonicPolynomial_norm_le {n : ℕ} (d : Fin (n + 1) → ℝ) {D R : ℝ}
    (hD : 0 ≤ D) (hcoeff : ∀ j, |d j| ≤ D) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(innerMonicPolynomial d).eval z‖ ≤ innerPolynomialUpperBound n D R := by
  rw [innerMonicPolynomial_eval]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg z) hz (n + 1)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul (hcoeff j) (pow_le_pow_left₀ (norm_nonneg z) hz _)
      (pow_nonneg (norm_nonneg z) _) hD

#print axioms innerPolynomialUpperBound_positive
#print axioms innerMonicPolynomial_norm_le

end Hilbert16.ScalarSubdivision
