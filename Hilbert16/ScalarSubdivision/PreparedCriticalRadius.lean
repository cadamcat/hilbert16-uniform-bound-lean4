import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ShiftedPureStateScaling
/-! # Pure radius scales of full regular critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

theorem positiveCenterPiece_clockBasePoint (C : RegularCriticalBranch P B n θ)
    (x : Space (a + 2)) :
    clockBasePoint C.positiveCenterPiece x = clockBasePoint P x := by
  rw [clockBasePoint_eq, clockBasePoint_eq, C.positiveCenterPiece_coordinate]

/-- Full-cell preparation fixes either the zero radius or a positive
pure monomial on every fiber, before the lower jet restrictions.
Source: 09-subdivision.tex:433–470. -/
theorem prepared_radius_dichotomy (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (Q : PreparedFamily V (C.preparationData earlier)) :
    (∀ q ∈ V, C.radius q = 0) ∨
      ((∀ p ∈ parameterBase V, 0 < Q.coefficient (radiusIndex n m) p) ∧
        ∀ q ∈ V, 0 < C.radius q ∧
          0 < PreparedFamily.clockScale Q (radiusIndex n m) (Fin.init q) (q (Fin.last a))) := by
  have hf : ∀ q ∈ V, 0 ≤ C.preparationData earlier (radiusIndex n m) q := by
    intro q _
    rw [C.preparationData_radius earlier q]
    exact C.radius_nonneg q
  have h := PreparedFamily.nonnegative_dichotomy Q (radiusIndex n m) hf
  simpa only [C.preparationData_radius earlier] using h

def preparedRadiusScale (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (Q : PreparedFamily V (C.preparationData earlier)) (q : Space (a + 1)) : ℝ :=
  PreparedFamily.clockScale Q (radiusIndex n m) (Fin.init q) (q (Fin.last a))

theorem preparedRadiusScale_eq (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (Q : PreparedFamily V (C.preparationData earlier))
    {q : Space (a + 1)} (hq : q ∈ V) :
    C.preparedRadiusScale earlier Q q =
      PreparedFamily.pureRepresentative Q (radiusIndex n m) q :=
  (PreparedFamily.pureRepresentative_eq_clockScale Q _ hq).symm

/-- The small-slope test in the prepared Euler clock is exactly the
old-clock logarithmic derivative test. Source: 09-subdivision.tex:479–510. -/
theorem preparedRadiusScale_slope_ratio (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (Q : PreparedFamily V (C.preparationData earlier))
    (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0)
    {q : Space (a + 1)} (hq : q ∈ V) :
    innerScalingSlope (C.preparedRadiusScale earlier Q) q /
        C.innerLeading q 1 (C.preparedRadiusScale earlier Q q) =
      (Q.exponent (radiusIndex n m) : ℝ) /
        (((q (Fin.last a) - Q.center (Fin.init q)) / q (Fin.last a)) *
          C.innerLeading q 1 (C.preparedRadiusScale earlier Q q)) := by
  have hp : Fin.init q ∈ parameterBase V :=
    ⟨q (Fin.last a), by simpa only [Fin.snoc_init_self] using hq⟩
  have hs : C.preparedRadiusScale earlier Q q ≠ 0 :=
    mul_ne_zero (hne _ hp) (ne_of_gt (Real.rpow_pos_of_pos (Q.centerSign q hq) _))
  have hL := C.innerLeading_ne_zero (hV hq) one_ne_zero hs
  have h := shiftedPureScale_slope_ratio (Q.coefficient (radiusIndex n m)) Q.center
    Q.side (Q.exponent (radiusIndex n m)) (Fin.init q) (hne _ hp) (Q.centerSign q hq)
    (ne_of_gt (C.base_clock_positive (hV hq))) hL
  simpa only [innerScalingSlope, preparedRadiusScale, PreparedFamily.clockScale,
    clockDerivative, Fin.init_snoc, Fin.snoc_last] using h

end RegularCriticalBranch

#print axioms RegularCriticalBranch.positiveCenterPiece_clockBasePoint
#print axioms RegularCriticalBranch.prepared_radius_dichotomy
#print axioms RegularCriticalBranch.preparedRadiusScale_eq
#print axioms RegularCriticalBranch.preparedRadiusScale_slope_ratio

end Hilbert16.ScalarSubdivision
