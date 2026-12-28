import Mathlib.Analysis.Calculus.Deriv.Mul
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Exact state derivatives of actual prepared normalized rational fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The prepared identity holds along the entire state fiber, retaining
the full scale-to-clock multiplier. Source: 09-subdivision.tex:384–401. -/
theorem preparedScaledSplit_state_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) (z : ℝ) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    let v := clockBasePoint P x
    (rationalStateFunction M q
      (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (stateProfileArguments (preparedScaledOrdinary R Q p)
          ((preparedScaledProfiles R Q).value p τ 1) z)))).re =
      Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y) *
        ((R.numerator v).eval z / (R.denominator v).eval z) := by
  dsimp only
  unfold preparedRationalSplitMap
  rw [statePureArgumentMap_complexify, statePureArgumentMap_scaledInput,
    preparedScaledRationalCoefficientMap_state_coefficients_actual R hC hopen Q E hx z,
    rationalStateFunction_arguments]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,
    ← RationalScalarData.eval_eq_sum_coeff _ (R.numerator_degree _),
    ← RationalScalarData.eval_eq_sum_coeff _ (R.denominator_degree _), mul_div_assoc]
  rfl

/-- Differentiation is along the state while all prepared coefficients
and time profiles are held fixed. Source: 09-subdivision.tex:365–401. -/
theorem preparedScaledSplit_state_derivative_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) (z : ℝ) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    let v := clockBasePoint P x
    deriv (fun s : ℝ => (rationalStateFunction M q
      (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (stateProfileArguments (preparedScaledOrdinary R Q p)
          ((preparedScaledProfiles R Q).value p τ 1) s)))).re) z =
      Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y) *
        deriv (fun s : ℝ => (R.numerator v).eval s / (R.denominator v).eval s) z := by
  dsimp only
  have hfun := funext (preparedScaledSplit_state_actual R hC hopen Q E hx)
  rw [hfun, deriv_const_mul_field]

#print axioms preparedScaledSplit_state_actual
#print axioms preparedScaledSplit_state_derivative_actual

end Hilbert16.ScalarSubdivision
