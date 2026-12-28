import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledCoefficientValues
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Numerator margins retaining the prepared scale-to-clock unit -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem preparedScaledSplit_numerator_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let y := preparationArguments Q p ((preparedClockPiece P hC hopen Q).coordinate x).1
    rationalStateNumerator M q
      (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (terminalStateArguments (preparedClockPiece P hC hopen Q)
          (preparedScaledOrdinary R Q) (preparedScaledProfiles R Q) x))) =
      ((Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y) *
        (R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ) := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
  have hreal := statePureArgumentMap_scaledInput R Q p τ (P.coordinate x).2
  have hcomplex : statePureArgumentMap (scaledPreparedPowers R Q)
      (complexify (terminalStateArguments (preparedClockPiece P hC hopen Q)
        (preparedScaledOrdinary R Q) (preparedScaledProfiles R Q) x)) =
      complexify (preparedScaledCoefficientInput R Q p τ (P.coordinate x).2) :=
    (statePureArgumentMap_complexify (scaledPreparedPowers R Q) _).trans (congrArg complexify hreal)
  have hcoef := (congrArg (preparedRationalCoefficientMap E.scaleClockQuotient Q.side) hcomplex).trans
    (preparedScaledRationalCoefficientMap_coefficients_actual R hC hopen Q E hx)
  have h := congrArg (rationalStateNumerator M q) hcoef
  rw [rationalStateNumerator_complexify] at h
  simp only [stateProfileArguments, Fin.append_left, Fin.append_right] at h
  simp_rw [mul_assoc] at h
  rw [← Finset.mul_sum,
    ← RationalScalarData.eval_eq_sum_coeff _ (R.numerator_degree _)] at h
  exact h

/-- The common upper bound for the clock-to-scale unit quotient gives
a lower bound for its reciprocal multiplier. Source: 09-subdivision.tex:384–401. -/
theorem preparedScaledSplit_numerator_margin {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {η : ℝ} (hnum : ∀ x ∈ preparedClockRegion P C,
      η ≤ |(R.numerator (clockBasePoint P x)).eval (P.coordinate x).2|)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    η / E.scaleClockQuotient.bound ≤ ‖rationalStateNumerator M q
      (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (terminalStateArguments (preparedClockPiece P hC hopen Q)
          (preparedScaledOrdinary R Q) (preparedScaledProfiles R Q) x)))‖ := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let y := preparationArguments Q p ((preparedClockPiece P hC hopen Q).coordinate x).1
  let k := Fin.last ((M + 1) + (q + 1))
  let u := E.scaleClockQuotient.value k (complexify y)
  have hy : y ∈ argumentCube Q.argumentCount := preparedClockPiece_bounded_arguments P hC hopen Q x hx
  have hdom := E.scaleClockQuotient.cube ⟨y, hy, rfl⟩
  have hu : u ≠ 0 := E.scaleClockQuotient.nonzero k _ hdom
  have hb : ‖u‖ ≤ E.scaleClockQuotient.bound := (E.scaleClockQuotient.bounded k _ hdom).1
  have hB : 0 < E.scaleClockQuotient.bound := zero_lt_one.trans_le E.scaleClockQuotient.bound_one
  have hunit : u = ((Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y : ℝ) : ℂ) := by
    rw [show u = E.scaleClockQuotient.value k (complexify y) from rfl,
      E.scaleClockQuotient.real_eq k y hy]
    simp only [scaleClockUnitFamily, k, Fin.snoc_last, scaledClockSlot, scaledScaleSlot]
  have hside : ‖(Q.side : ℂ)‖ = 1 := by
    rcases Q.sideSign with h | h <;> simp [h]
  rw [preparedScaledSplit_numerator_actual R hC hopen Q E hx, Complex.ofReal_mul,
    Complex.ofReal_div, ← hunit, norm_mul, norm_div, hside]
  calc
    η / E.scaleClockQuotient.bound ≤
        ‖(((R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ)‖ /
          E.scaleClockQuotient.bound :=
      div_le_div_of_nonneg_right (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hnum x hx) hB.le
    _ ≤ ‖(((R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ)‖ / ‖u‖ :=
      div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hu) hb
    _ = _ := by ring

#print axioms preparedScaledSplit_numerator_actual
#print axioms preparedScaledSplit_numerator_margin

end Hilbert16.ScalarSubdivision
