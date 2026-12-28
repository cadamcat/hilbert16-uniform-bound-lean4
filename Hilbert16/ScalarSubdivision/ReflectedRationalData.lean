import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.StateReflection
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Finite rational scalar data under state reflection -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem stateReflectionPiece_clockBasePoint (x : Space (a + 2)) :
    clockBasePoint (stateReflectionPiece P) x = clockBasePoint P x := by
  rw [clockBasePoint_eq, clockBasePoint_eq]
  rfl

def RationalScalarData.reflection (R : RationalScalarData P M q) :
    RationalScalarData (stateReflectionPiece P) M q where
  numerator v := -translatedPolynomial (R.numerator v) 0 (-1)
  denominator v := translatedPolynomial (R.denominator v) 0 (-1)
  numerator_degree v := by
    rw [Polynomial.natDegree_neg]
    exact (natDegree_translatedPolynomial_le _ _ _).trans (R.numerator_degree v)
  denominator_degree v := (natDegree_translatedPolynomial_le _ _ _).trans (R.denominator_degree v)
  denominator_nonzero x hx := by
    rw [stateReflectionPiece_clockBasePoint, eval_translatedPolynomial]
    simpa only [stateReflectionPiece_coordinate, zero_add, neg_one_mul, neg_neg] using
      R.denominator_nonzero x hx
  actual x hx := by
    change -P.scalar _ (stateReflection (stateReflection (P.coordinate x))) = _
    rw [stateReflection_stateReflection, stateReflectionPiece_clockBasePoint,
      Polynomial.eval_neg, eval_translatedPolynomial, eval_translatedPolynomial]
    simp only [stateReflectionPiece_coordinate, zero_add, neg_one_mul, neg_neg]
    rw [neg_div, ← R.actual x hx]

#print axioms stateReflectionPiece_clockBasePoint
#print axioms RationalScalarData.reflection

end Hilbert16.ScalarSubdivision
