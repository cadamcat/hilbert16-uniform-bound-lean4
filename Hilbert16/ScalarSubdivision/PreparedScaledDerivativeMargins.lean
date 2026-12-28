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
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledStateDerivatives
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Prepared unit bounds for normalized state-derivative margins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem preparedScaled_unit_multiplier_bounds {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let y := preparationArguments Q p ((preparedClockPiece P hC hopen Q).coordinate x).1
    let α := Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y)
    1 / E.scaleClockQuotient.bound ≤ |α| ∧ |α| ≤ E.scaleClockQuotient.bound := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let y := preparationArguments Q p ((preparedClockPiece P hC hopen Q).coordinate x).1
  let k := Fin.last ((M + 1) + (q + 1))
  let u := E.scaleClockQuotient.value k (complexify y)
  have hy : y ∈ argumentCube Q.argumentCount := preparedClockPiece_bounded_arguments P hC hopen Q x hx
  have hdom := E.scaleClockQuotient.cube ⟨y, hy, rfl⟩
  have hu : u ≠ 0 := E.scaleClockQuotient.nonzero k _ hdom
  have hb := E.scaleClockQuotient.bounded k _ hdom
  have hunit : u = ((Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y : ℝ) : ℂ) := by
    rw [show u = E.scaleClockQuotient.value k (complexify y) from rfl,
      E.scaleClockQuotient.real_eq k y hy]
    simp only [scaleClockUnitFamily, k, Fin.snoc_last, scaledClockSlot, scaledScaleSlot]
  have hnorm : ‖u‖ = |Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y| := by
    rw [hunit, Complex.norm_real, Real.norm_eq_abs]
  have hside : |Q.side| = 1 := by
    rcases Q.sideSign with h | h <;> simp [h]
  dsimp only
  rw [abs_div, hside, ← hnorm]
  refine ⟨div_le_div_of_nonneg_left zero_le_one (norm_pos_iff.mpr hu) hb.1, ?_⟩
  simpa only [norm_inv, one_div] using hb.2

/-- A selected normalized rational derivative margin persists after
preparation with a uniform positive multiplier loss.
Source: 09-subdivision.tex:365–401. -/
theorem preparedScaledSplit_state_derivative_margin {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {ν : ℝ} (hν : 0 ≤ ν)
    (hmargin : ∀ x ∈ preparedClockRegion P C,
      ν ≤ |deriv (fun z : ℝ => (R.numerator (clockBasePoint P x)).eval z /
        (R.denominator (clockBasePoint P x)).eval z) (P.coordinate x).2|)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    ν / E.scaleClockQuotient.bound ≤ |deriv (fun z : ℝ => (rationalStateFunction M q
      (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (stateProfileArguments (preparedScaledOrdinary R Q p)
          ((preparedScaledProfiles R Q).value p τ 1) z)))).re) (P.coordinate x).2| := by
  dsimp only
  rw [preparedScaledSplit_state_derivative_actual R hC hopen Q E hx, abs_mul]
  have hm := (preparedScaled_unit_multiplier_bounds R hC hopen Q E hx).1
  calc
    ν / E.scaleClockQuotient.bound = (1 / E.scaleClockQuotient.bound) * ν := by ring
    _ ≤ _ := mul_le_mul hm (hmargin x hx) hν (abs_nonneg _)

theorem preparedScaledSplit_state_value_bound {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) (z : ℝ) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    |(rationalStateFunction M q
      (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (stateProfileArguments (preparedScaledOrdinary R Q p)
          ((preparedScaledProfiles R Q).value p τ 1) z)))).re| ≤
      E.scaleClockQuotient.bound * |(R.numerator (clockBasePoint P x)).eval z /
        (R.denominator (clockBasePoint P x)).eval z| := by
  dsimp only
  rw [preparedScaledSplit_state_actual R hC hopen Q E hx z, abs_mul]
  exact mul_le_mul_of_nonneg_right (preparedScaled_unit_multiplier_bounds R hC hopen Q E hx).2 (abs_nonneg _)

#print axioms preparedScaled_unit_multiplier_bounds
#print axioms preparedScaledSplit_state_derivative_margin
#print axioms preparedScaledSplit_state_value_bound

end Hilbert16.ScalarSubdivision
