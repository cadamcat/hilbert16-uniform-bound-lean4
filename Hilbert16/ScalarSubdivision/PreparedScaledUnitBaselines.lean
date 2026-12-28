import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Zero-profile unit arguments stay inside the closed preparation cube -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def zeroScaledUnitArguments {C : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily C R.preparationData)
    (y : Space (Q.argumentCount + ((M + 1) + (q + 1)))) : Space Q.argumentCount :=
  fun k => if Q.argumentExponent k = 0 then y (Fin.castAdd ((M + 1) + (q + 1)) k) else 0

theorem zeroScaledUnitArguments_continuous {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData) :
    Continuous (zeroScaledUnitArguments R Q) := by
  apply continuous_pi
  intro k
  by_cases h : Q.argumentExponent k = 0 <;>
    simp only [zeroScaledUnitArguments, h, ↓reduceIte]
  · exact continuous_apply _
  · exact continuous_const

theorem zeroScaledUnitArguments_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion P C) :
    zeroScaledUnitArguments R Q (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j))) ∈
      argumentCube Q.argumentCount := by
  have hy := preparedClockPiece_bounded_arguments P hC hopen Q x hx
  intro k
  by_cases h : Q.argumentExponent k = 0
  · have hk := hy k
    simpa [zeroScaledUnitArguments, preparedScaledOrdinary, ordinaryPureData,
      scaledPreparedMonomials, scaledPreparedPowers, h, Real.rpow_eq_pow] using hk
  · simp only [zeroScaledUnitArguments, h, ↓reduceIte, abs_zero, zero_le_one]

theorem preparedScaled_zero_unit_arguments {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (y : Space (Q.argumentCount + ((M + 1) + (q + 1)))) (z : ℝ) :
    preparedRationalUnitArguments (statePureArgumentMap (scaledPreparedPowers R Q)
      (complexify (stateProfileArguments y (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) z))) =
        complexify (zeroScaledUnitArguments R Q y) := by
  rw [statePureArgumentMap_complexify]
  funext k
  simp only [preparedRationalUnitArguments, complexify, statePureArgumentMap,
    stateProfileArguments, reconstructPureArguments, zeroScaledUnitArguments,
    scaledPreparedPowers, Fin.append_left, Fin.append_right, Pi.zero_apply]

/-- Every zero-profile unit tuple in the closure of the actual paired
ordinary-state image lies in the original closed cube. No bound on the
separate positive scale or old clock is required.
Source: 09-subdivision.tex:384–401. -/
theorem preparedScaled_baseline_unit_domain {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {v : Space (Q.argumentCount + ((M + 1) + (q + 1))) × ℝ}
    (hv : v ∈ closure ((fun x : Space (a + 2) =>
      (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
        preparedClockRegion P C)) :
    preparedRationalUnitArguments (statePureArgumentMap (scaledPreparedPowers R Q)
      (complexify (stateProfileArguments v.1 (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2))) ∈
        E.scaleClockQuotient.domain := by
  let Z := fun v : Space (Q.argumentCount + ((M + 1) + (q + 1))) × ℝ =>
    zeroScaledUnitArguments R Q v.1
  have hZ : Continuous Z := (zeroScaledUnitArguments_continuous R Q).comp continuous_fst
  have hmaps : MapsTo Z ((fun x : Space (a + 2) =>
      (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
        preparedClockRegion P C) (argumentCube Q.argumentCount) := by
    rintro _ ⟨x, hx, rfl⟩
    exact zeroScaledUnitArguments_actual R hC hopen Q hx
  have hlim := hmaps.closure_of_continuousOn hZ.continuousOn
  rw [(argumentCube_isCompact Q.argumentCount).isClosed.closure_eq] at hlim
  rw [preparedScaled_zero_unit_arguments]
  exact E.scaleClockQuotient.cube ⟨Z v, hlim hv, rfl⟩

#print axioms zeroScaledUnitArguments_continuous
#print axioms zeroScaledUnitArguments_actual
#print axioms preparedScaled_zero_unit_arguments
#print axioms preparedScaled_baseline_unit_domain

end Hilbert16.ScalarSubdivision
