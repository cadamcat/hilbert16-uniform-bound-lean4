import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PolynomialRoots
/-! # Polynomial families with definable coefficients

The pole split uses a numerator and a denominator only through their fibers:
real polynomials in the state whose coefficients are globally subanalytic
functions of the base point, with a uniform degree bound. Rational weighting
changes only these base coefficients.
Source: 09-subdivision.tex:148–232,617–624.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-- A family of real polynomials over a base space, with globally definable
coefficients and a uniform degree bound. -/
structure PolyFamily_w (n : ℕ) where
  fib : Space n → Polynomial ℝ
  totalDegree : ℕ
  natDegree_le : ∀ p, (fib p).natDegree ≤ totalDegree
  coeff_definable : ∀ k, GloballySubanalyticOn univ (fun p => (fib p).coeff k)

/-- The fiber of a polynomial family. -/
def fiberPolynomial_w {n : ℕ} (f : PolyFamily_w n) (p : Space n) : Polynomial ℝ := f.fib p

theorem natDegree_fiberPolynomial_le_w {n : ℕ} (f : PolyFamily_w n) (p : Space n) :
    (fiberPolynomial_w f p).natDegree ≤ f.totalDegree := f.natDegree_le p

theorem fiberPolynomial_definable_w {n : ℕ} (f : PolyFamily_w n) {B : Set (Space n)}
    (hB : GloballySubanalytic B) : DefinablePolynomialFamily B (fiberPolynomial_w f) :=
  fun k => globallySubanalyticOn_mono (f.coeff_definable k) hB (subset_univ _)

/-- The base points with a nonzero fiber. -/
def polynomialNonzeroBase_w {n : ℕ} (f : PolyFamily_w n) : Set (Space n) :=
  {p | fiberPolynomial_w f p ≠ 0}

end Hilbert16.ScalarSubdivision
