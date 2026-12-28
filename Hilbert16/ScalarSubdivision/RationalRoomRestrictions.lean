import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
/-! # Exact rational disk certificates on physical chart restrictions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A}

theorem clockBasePoint_eq_of_coordinate_eq (hcoord : Q.coordinate = P.coordinate) :
    clockBasePoint Q = clockBasePoint P := by
  funext x
  rw [clockBasePoint_eq, clockBasePoint_eq, hcoord]

/-- A physical restriction with the same coordinates and scalar retains
the exact raw polynomials, not just an existence statement for another
rational representation. Source: 09-subdivision.tex:566–573. -/
def RationalScalarData.restrictTo (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) : RationalScalarData Q M q where
  numerator := R.numerator
  denominator := R.denominator
  numerator_degree := R.numerator_degree
  denominator_degree := R.denominator_degree
  denominator_nonzero x hx := by
    rw [clockBasePoint_eq_of_coordinate_eq hcoord, hcoord]
    exact R.denominator_nonzero x (hsub hx)
  actual x hx := by
    rw [clockBasePoint_eq_of_coordinate_eq hcoord, hcoord, hscalar]
    exact R.actual x (hsub hx)

theorem RationalScalarData.restrictTo_definable (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) {U : Set (Space (a + 1))} (hR : R.DefinableOn U) :
    (R.restrictTo hsub hcoord hscalar).DefinableOn U := hR

theorem RationalScalarData.restrictTo_numerator_ne (R : RationalScalarData P M q)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {x : Space (a + 2)} (hx : x ∈ Q.region) :
    (R.restrictTo hsub hcoord hscalar).numerator (clockBasePoint Q x) ≠ 0 := by
  change R.numerator (clockBasePoint Q x) ≠ 0
  rw [clockBasePoint_eq_of_coordinate_eq hcoord]
  exact hN x (hsub hx)

/-- The larger disk, pole-free denominator and coefficient base survive
the same physical restriction. Source: 09-subdivision.tex:566–573. -/
def RationalDiskData.restrictTo {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar) :
    RationalDiskData (R.restrictTo hsub hcoord hscalar) ρ where
  base := D.base
  base_definable := D.base_definable
  base_actual x hx := by
    rw [clockBasePoint_eq_of_coordinate_eq hcoord]
    exact D.base_actual x (hsub hx)
  radius_positive := D.radius_positive
  state_small x hx := by
    rw [hcoord]
    exact D.state_small x (hsub hx)
  denominator_regular := D.denominator_regular

#print axioms clockBasePoint_eq_of_coordinate_eq
#print axioms RationalScalarData.restrictTo
#print axioms RationalScalarData.restrictTo_definable
#print axioms RationalScalarData.restrictTo_numerator_ne
#print axioms RationalDiskData.restrictTo

end Hilbert16.ScalarSubdivision
