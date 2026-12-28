import Hilbert16.ScalarSubdivision.ComplexProductBounds
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.ReciprocalCorrections
/-! # Bounded normalized rational coefficient families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def inversePolePolynomial {q : ℕ} (u : Fin q → ℂ) : Polynomial ℂ :=
  ∏ k, (1 - Polynomial.C (u k) * Polynomial.X)

theorem inversePolePolynomial_eval {q : ℕ} (u : Fin q → ℂ) (z : ℂ) :
    (inversePolePolynomial u).eval z = ∏ k, (1 - u k * z) := by
  unfold inversePolePolynomial
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Bounded inverse poles give a fixed analytic margin and a uniform
upper estimate for normalized bounded-degree numerators.
Source: 09-subdivision.tex:326–340. -/
def NormalizedRationalUpperBoundStatement : Prop :=
  ∀ (M q : ℕ) (P : Polynomial ℝ) (u : Fin q → ℂ) (R B : ℝ),
    0 ≤ R → 0 ≤ B → 2 * R * B ≤ 1 / 2 →
    P.natDegree ≤ M → polynomialCoefficientScale M P = 1 →
    (∀ k, ‖u k‖ ≤ B) → ∀ z : ℂ, ‖z‖ ≤ 2 * R →
      (inversePolePolynomial u).eval z ≠ 0 ∧
      ‖P.eval₂ Complex.ofRealHom z / (inversePolePolynomial u).eval z‖ ≤
        max 1 (2 * R) ^ M * (2 : ℝ) ^ q

end Hilbert16.ScalarSubdivision
