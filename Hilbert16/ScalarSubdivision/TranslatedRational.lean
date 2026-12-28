import Mathlib.Algebra.Polynomial.Eval.Degree
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.MovingCenter
/-! # Rational state fields after moving-center translation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

def translatedPolynomial (P : Polynomial ℝ) (c σ : ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.C c + Polynomial.C σ * Polynomial.X)

theorem eval_translatedPolynomial (P : Polynomial ℝ) (c σ u : ℝ) :
    (translatedPolynomial P c σ).eval u = P.eval (c + σ * u) := by
  simp [translatedPolynomial]

theorem natDegree_translatedPolynomial_le (P : Polynomial ℝ) (c σ : ℝ) :
    (translatedPolynomial P c σ).natDegree ≤ P.natDegree := by
  have hlin : (Polynomial.C c + Polynomial.C σ * Polynomial.X).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (Polynomial.natDegree_C_mul_le σ Polynomial.X).trans (by simp)
  exact Polynomial.natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left P.natDegree hlin)

def translatedNumerator (N D : Polynomial ℝ) (c σ τ k : ℝ) : Polynomial ℝ :=
  Polynomial.C σ * translatedPolynomial N c σ -
    Polynomial.C (σ * τ * k) * translatedPolynomial D c σ

theorem natDegree_translatedNumerator_le (N D : Polynomial ℝ) (c σ τ k : ℝ) :
    (translatedNumerator N D c σ τ k).natDegree ≤ max N.natDegree D.natDegree := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  exact max_le_max
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_translatedPolynomial_le N c σ))
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_translatedPolynomial_le D c σ))

/-- The derivative correction adds a scalar multiple of the denominator to
the numerator, preserving a uniform state-degree bound.
Source: 09-subdivision.tex:164–174. -/
theorem translatedRational_identity (N D : Polynomial ℝ) (c σ τ k u : ℝ)
    (hD : D.eval (c + σ * u) ≠ 0) :
    σ * (N.eval (c + σ * u) / D.eval (c + σ * u)) - σ * τ * k =
      (translatedNumerator N D c σ τ k).eval u /
        (translatedPolynomial D c σ).eval u := by
  simp only [translatedNumerator, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, eval_translatedPolynomial]
  field_simp

theorem movingCenterScalar_rational {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (c : Space a → ℝ → ℝ) (σ : ℝ)
    (p : Space a) (τ u : ℝ) (N D : Polynomial ℝ)
    (hR : P.scalar p (τ, c p τ + σ * u) =
      N.eval (c p τ + σ * u) / D.eval (c p τ + σ * u))
    (hD : D.eval (c p τ + σ * u) ≠ 0) :
    movingCenterScalar P c σ p (τ, u) =
      (translatedNumerator N D (c p τ) σ τ (deriv (c p) τ)).eval u /
        (translatedPolynomial D (c p τ) σ).eval u := by
  change σ * P.scalar p (τ, c p τ + σ * u) - σ * τ * deriv (c p) τ = _
  rw [hR]
  exact translatedRational_identity N D _ _ _ _ _ hD

#print axioms natDegree_translatedNumerator_le
#print axioms translatedRational_identity
#print axioms movingCenterScalar_rational

end Hilbert16.ScalarSubdivision
