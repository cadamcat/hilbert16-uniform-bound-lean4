import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.ScalarSubdivision.FactorizationStrata
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Analytic pole tuples with exact multiplicities on regular bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- A finite analytic cover of all nonzero polynomial fibers. Each fixed
tuple contains every pole with its full multiplicity.
Source: 09-subdivision.tex:158–170. -/
structure RegularPolynomialFactorizations_w {n : ℕ}
    (f : PolyFamily_w (n)) where
  count : ℕ
  base : Fin count → Set (Space n)
  baseDefinable : ∀ j, GloballySubanalytic (base j)
  degree : Fin count → ℕ
  degree_bounded : ∀ j, degree j ≤ f.totalDegree
  degree_actual : ∀ j p, p ∈ base j → degree j = (fiberPolynomial_w f p).natDegree
  nonzero : ∀ j p, p ∈ base j → fiberPolynomial_w f p ≠ 0
  pole : (j : Fin count) → Fin (degree j) → Space n → ℂ
  pole_real_definable : ∀ j i, GloballySubanalyticOn (base j) (fun p => (pole j i p).re)
  pole_imaginary_definable : ∀ j i,
    GloballySubanalyticOn (base j) (fun p => (pole j i p).im)
  pole_analytic : ∀ j i, AnalyticOn ℝ (pole j i) (base j)
  factorization : ∀ j p, p ∈ base j →
    (fiberPolynomial_w f p).map Complex.ofRealHom =
      Polynomial.C ((fiberPolynomial_w f p).leadingCoeff : ℂ) *
        ∏ i, (Polynomial.X - Polynomial.C (pole j i p))
  covers : ∀ p, p ∈ polynomialNonzeroBase_w f ↔ ∃ j, p ∈ base j

theorem RegularPolynomialFactorizations_w.eval {n : ℕ}
    {f : PolyFamily_w (n)} (F : RegularPolynomialFactorizations_w f)
    (j : Fin F.count) (p : Space n) (hp : p ∈ F.base j) (z : ℂ) :
    (fiberPolynomial_w f p).eval₂ Complex.ofRealHom z =
      ((fiberPolynomial_w f p).leadingCoeff : ℂ) * ∏ i, (z - F.pole j i p) := by
  rw [← Polynomial.eval_map, F.factorization j p hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  exact (map_prod (Polynomial.evalRingHom z) _ _).trans (by simp)

#print axioms RegularPolynomialFactorizations_w.eval

end Hilbert16.ScalarSubdivision
