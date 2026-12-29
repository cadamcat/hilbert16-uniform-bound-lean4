import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # The prepared denominator is the original normalized denominator -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem preparedScaledSplit_denominator_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    rationalStateDenominator M q
      (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (terminalStateArguments (preparedClockPiece P hC hopen Q)
          (preparedScaledOrdinary R Q) (preparedScaledProfiles R Q) x))) =
      (((R.denominator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ) := by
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
  have h := congrArg (rationalStateDenominator M q) hcoef
  rw [rationalStateDenominator_complexify] at h
  simp only [stateProfileArguments, Fin.append_left, Fin.append_right] at h
  rw [← RationalScalarData.eval_eq_sum_coeff _ (R.denominator_degree _)] at h
  exact h

end Hilbert16.ScalarSubdivision
