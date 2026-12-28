import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
/-! # Actual coefficient and balance-radius regularity on prepared cells -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

theorem balanceRadius_definable (C : RegularCriticalBranch P B n θ) (j : Fin (n + 1)) :
    GloballySubanalyticOn C.center.base (fun q =>
      coefficientBalanceRadius (C.coefficient (n + 1) q)
        (fun j : Fin (n + 1) => C.coefficient j.val q) j) := by
  exact globallySubanalyticOn_rpow_inv_nat (n + 1 - j.val)
    (Nat.ne_of_gt (Nat.sub_pos_of_lt j.isLt))
    (globallySubanalyticOn_abs (globallySubanalyticOn_div
      (C.coefficient_definable j.val) (C.coefficient_definable (n + 1))))
    (fun _ _ => abs_nonneg _)

theorem prepared_coefficient_continuous (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V (C.preparationData earlier)) (k : Fin (n + 2)) (p : Space a) :
    ContinuousOn (fun z : Plane => C.coefficient k.val
      (clockBasePoint C.positiveCenterPiece (Fin.append p (planeCoordinates z))))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion C.positiveCenterPiece V} := by
  simpa only [preparationData, Fin.append_left] using
    preparedClockDatum_continuous C.positiveCenterPiece hdef hopen Q
      (Fin.castAdd (5 + m) k) p

theorem prepared_radius_continuous (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V (C.preparationData earlier)) (p : Space a) :
    ContinuousOn (fun z : Plane => C.radius
      (clockBasePoint C.positiveCenterPiece (Fin.append p (planeCoordinates z))))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion C.positiveCenterPiece V} := by
  simpa only [C.preparationData_radius earlier] using
    preparedClockDatum_continuous C.positiveCenterPiece hdef hopen Q (radiusIndex n m) p

/-- Preparation supplies physical continuity even at zero lower
coefficients and on lower-dimensional ordinary parameter cells.
Source: 09-subdivision.tex:433–465. -/
theorem prepared_balanceRadius_continuous (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V (C.preparationData earlier)) (j : Fin (n + 1)) (p : Space a) :
    ContinuousOn (fun z : Plane => coefficientBalanceRadius
      (C.coefficient (n + 1) (clockBasePoint C.positiveCenterPiece (Fin.append p (planeCoordinates z))))
      (fun k : Fin (n + 1) => C.coefficient k.val
        (clockBasePoint C.positiveCenterPiece (Fin.append p (planeCoordinates z)))) j)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion C.positiveCenterPiece V} := by
  have hlow := C.prepared_coefficient_continuous earlier hdef hopen Q j.castSucc p
  have hlead := C.prepared_coefficient_continuous earlier hdef hopen Q (Fin.last (n + 1)) p
  have hratio := (hlow.div hlead (fun z hz => C.coefficient_leading_ne_zero (hV hz.2))).abs
  have h := hratio.rpow_const (p := (((n + 1 - j.val : ℕ) : ℝ)⁻¹))
    (fun _ _ => Or.inr (by positivity))
  simpa only [coefficientBalanceRadius, Fin.val_castSucc, Fin.val_last, Real.rpow_eq_pow,
    Pi.div_apply] using h

end RegularCriticalBranch

#print axioms RegularCriticalBranch.balanceRadius_definable
#print axioms RegularCriticalBranch.prepared_coefficient_continuous
#print axioms RegularCriticalBranch.prepared_radius_continuous
#print axioms RegularCriticalBranch.prepared_balanceRadius_continuous

end Hilbert16.ScalarSubdivision
