import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedSlopeSubdivision
import Hilbert16.ScalarSubdivision.ShiftedPureStateScaling
/-! # Exact prepared leading factors and logarithmic drift on critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

variable (C : RegularCriticalBranch P B n θ)
  (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
  (Q : PreparedFamily V (C.preparationData earlier))

theorem preparedRadiusScale_value_reg (x : Space (a + 2)) :
    C.preparedRadiusScale earlier Q (clockBasePoint P x) =
      preparedScaleValue C.positiveCenterPiece Q (radiusIndex n m) x := by
  simp only [preparedRadiusScale, preparedScaleValue, clockBasePoint_eq,
    C.positiveCenterPiece_coordinate, Fin.init_snoc, Fin.snoc_last]

theorem preparedEulerLeading_critical_reg (x : Space (a + 2)) :
    preparedEulerLeading C.positiveCenterPiece Q (radiusIndex n m)
        (criticalLeadingSlot_reg n m) n x =
      preparedEulerMultiplier C.positiveCenterPiece Q x *
        C.innerLeading (clockBasePoint P x) 1
          (C.preparedRadiusScale earlier Q (clockBasePoint P x)) := by
  simp only [preparedEulerLeading, C.preparationData_leading_reg earlier,
    C.positiveCenterPiece_clockBasePoint, ← C.preparedRadiusScale_value_reg earlier Q x,
    innerLeading, one_mul]
  ring

/-- The logarithmic drift after changing clocks is the fixed rational
preparation exponent, even when the old drift is unbounded.
Source: 09-subdivision.tex:479–493,516–541. -/
theorem preparedRadiusScale_newDrift_reg (hV : V ⊆ C.center.base)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0)
    {q : Space (a + 1)} (hq : q ∈ V) :
    ((q (Fin.last a) - Q.center (Fin.init q)) / q (Fin.last a)) *
      innerScalingSlope (C.preparedRadiusScale earlier Q) q =
        (Q.exponent (radiusIndex n m) : ℝ) := by
  have hp : Fin.init q ∈ parameterBase V :=
    ⟨q (Fin.last a), by simpa only [Fin.snoc_init_self] using hq⟩
  have ht : q (Fin.last a) ≠ 0 := ne_of_gt (C.base_clock_positive (hV hq))
  have hs : C.preparedRadiusScale earlier Q q ≠ 0 :=
    mul_ne_zero (hne _ hp) (ne_of_gt (Real.rpow_pos_of_pos (Q.centerSign q hq) _))
  have h := shiftedPureScale_logarithmic_derivative
    (Q.coefficient (radiusIndex n m)) Q.center Q.side (Q.exponent (radiusIndex n m))
    (Fin.init q) (hne _ hp) (Q.centerSign q hq)
  change ((q (Fin.last a) - Q.center (Fin.init q)) / q (Fin.last a)) *
    (q (Fin.last a) * clockDerivative (C.preparedRadiusScale earlier Q) q /
      C.preparedRadiusScale earlier Q q) = _
  have hderiv : clockDerivative (C.preparedRadiusScale earlier Q) q =
      deriv (PreparedFamily.clockScale Q (radiusIndex n m) (Fin.init q)) (q (Fin.last a)) := by
    unfold clockDerivative preparedRadiusScale
    simp only [Fin.init_snoc, Fin.snoc_last]
  rw [hderiv]
  calc
    _ = (q (Fin.last a) - Q.center (Fin.init q)) *
        deriv (PreparedFamily.clockScale Q (radiusIndex n m) (Fin.init q)) (q (Fin.last a)) /
          C.preparedRadiusScale earlier Q q := by field_simp
    _ = _ := h

end RegularCriticalBranch

#print axioms RegularCriticalBranch.preparedRadiusScale_value_reg
#print axioms RegularCriticalBranch.preparedEulerLeading_critical_reg
#print axioms RegularCriticalBranch.preparedRadiusScale_newDrift_reg

end Hilbert16.ScalarSubdivision
