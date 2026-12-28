import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ShiftedDenominators
/-! # Actual finite rational certificates for the physical component charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} (A : PolynomialFieldFamily d a)

def horizontalRationalScalarData : RationalScalarData (horizontalPiece A)
    (clockWeightedPolynomial (horizontalClockPolynomial A.second)).totalDegree
    (horizontalClockPolynomial A.first).totalDegree where
  numerator := fiberPolynomial (clockWeightedPolynomial (horizontalClockPolynomial A.second))
  denominator := fiberPolynomial (horizontalClockPolynomial A.first)
  numerator_degree := natDegree_fiberPolynomial_le _
  denominator_degree := natDegree_fiberPolynomial_le _
  denominator_nonzero := horizontalClock_denominator_at A
  actual x hx := by
    rw [clockBasePoint_eq]
    exact horizontalPiece_scalar_fibers A _ _ _

def verticalRationalScalarData : RationalScalarData (verticalPiece A)
    (clockWeightedPolynomial (verticalClockPolynomial A.first)).totalDegree
    (verticalClockPolynomial A.second).totalDegree where
  numerator := fiberPolynomial (clockWeightedPolynomial (verticalClockPolynomial A.first))
  denominator := fiberPolynomial (verticalClockPolynomial A.second)
  numerator_degree := natDegree_fiberPolynomial_le _
  denominator_degree := natDegree_fiberPolynomial_le _
  denominator_nonzero := verticalClock_denominator_at A
  actual x hx := by
    rw [clockBasePoint_eq]
    exact verticalPiece_scalar_fibers A _ _ _

#print axioms horizontalRationalScalarData
#print axioms verticalRationalScalarData

end Hilbert16.ScalarSubdivision
