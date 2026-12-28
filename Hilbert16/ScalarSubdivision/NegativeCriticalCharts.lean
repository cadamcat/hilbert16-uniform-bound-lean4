import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.ReflectedCriticalBranches
import Hilbert16.ScalarSubdivision.ReflectedRationalData
import Hilbert16.ScalarSubdivision.ReflectedUniformBoxes
import Hilbert16.ScalarSubdivision.SignedShear
import Hilbert16.ScalarSubdivision.StateReflection
/-! # The negative signed physical chart as a reflected positive center chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarIdentityPiece_eq_of_data {P R : ScalarIdentityPiece A}
    (hregion : P.region = R.region) (hcoordinate : P.coordinate = R.coordinate)
    (hscalar : P.scalar = R.scalar) (hclock : P.clockVelocity = R.clockVelocity) : P = R := by
  cases P
  cases R
  cases hregion
  cases hcoordinate
  cases hscalar
  cases hclock
  rfl

variable {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def negativeCenterPiece (C : RegularCriticalBranch P B n θ) : ScalarIdentityPiece A :=
  clockBandPiece P C.center (Or.inr rfl)

theorem negativeCenterPiece_coordinate (C : RegularCriticalBranch P B n θ)
    (x : Space (a + 2)) :
    C.negativeCenterPiece.coordinate x =
      ((P.coordinate x).1, C.center.center (clockBasePoint P x) - (P.coordinate x).2) := by
  simp only [negativeCenterPiece, clockBandPiece, movingCenterPiece, movingCenterCoordinate,
    signedShear, ClockBandCenter.value, clockBasePoint_eq, neg_one_mul, neg_sub]

/-- The full reflected positive chart is exactly the original negative
signed chart, including its physical region and moving-center drift.
Source: 09-subdivision.tex:158–174,403–419. -/
theorem reflected_positiveCenterPiece (C : RegularCriticalBranch P B n θ) :
    (reflectedCriticalBranch C).positiveCenterPiece = C.negativeCenterPiece := by
  apply scalarIdentityPiece_eq_of_data
  · ext x
    change (x ∈ P.region ∧ clockBasePoint (stateReflectionPiece P) x ∈ C.center.base ∧
      0 < 1 * (-(P.coordinate x).2 - -C.center.center (clockBasePoint (stateReflectionPiece P) x))) ↔
      (x ∈ P.region ∧ clockBasePoint P x ∈ C.center.base ∧
        0 < -1 * ((P.coordinate x).2 - C.center.center (clockBasePoint P x)))
    rw [stateReflectionPiece_clockBasePoint]
    simp only [one_mul, neg_sub_neg, neg_one_mul, neg_sub]
  · funext x
    rw [positiveCenterPiece_coordinate, negativeCenterPiece_coordinate,
      stateReflectionPiece_coordinate, reflectedCriticalBranch_center, stateReflectionPiece_clockBasePoint]
    simp only [neg_sub_neg]
  · funext p q
    have hvalue : (reflectedClockBandCenter C.center).value p = -C.center.value p := rfl
    change 1 * (-P.scalar p (stateReflection
      (signedShearInverse ((reflectedClockBandCenter C.center).value p) 1 q))) -
      1 * q.1 * deriv ((reflectedClockBandCenter C.center).value p) q.1 =
      -1 * P.scalar p (signedShearInverse (C.center.value p) (-1) q) -
        -1 * q.1 * deriv (C.center.value p) q.1
    rw [hvalue, deriv.neg]
    have hinverse : stateReflection (signedShearInverse (-C.center.value p) 1 q) =
        signedShearInverse (C.center.value p) (-1) q := by
      ext <;> simp [stateReflection, signedShearInverse] <;> ring
    rw [hinverse]
    ring
  · rfl

end RegularCriticalBranch

#print axioms scalarIdentityPiece_eq_of_data
#print axioms RegularCriticalBranch.reflected_positiveCenterPiece

end Hilbert16.ScalarSubdivision
