import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedZeroPatterns
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Nonzero ordinary amplitudes of prepared coefficient monomials -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem preparedCoefficientAmplitude_nonzero (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V)
    (hN : (R.numerator (clockBasePoint P x)).coeff r.val ≠ 0)
    (hD : (R.denominator (clockBasePoint P x)).coeff 0 ≠ 0) :
    preparedCoefficientAmplitude R Q r (fun j => x (Fin.castAdd 2 j)) ≠ 0 := by
  have hc (k) (hk : R.preparationData k (clockBasePoint P x) ≠ 0) :
      Q.coefficient k (fun j => x (Fin.castAdd 2 j)) ≠ 0 := by
    simpa only [clockBasePoint_eq, Fin.init_snoc] using
      mt (PreparedFamily.datum_zero_iff Q k (clockBasePoint P x) hx.2).mpr hk
  have hLdata : R.preparationData (scaledScaleSlot M q) (clockBasePoint P x) ≠ 0 := by
    rw [R.preparationData_scale]
    exact ne_of_gt (R.scale_positive x hx.1)
  have hNdata : R.preparationData (scaledNumeratorSlot M q r) (clockBasePoint P x) ≠ 0 := by
    simp only [scaledNumeratorSlot, R.preparationData_coefficient,
      ScaledRationalScalarData.coefficients, Fin.append_left]
    exact hN
  have hDdata : R.preparationData (scaledDenominatorSlot M q 0) (clockBasePoint P x) ≠ 0 := by
    simp only [scaledDenominatorSlot, R.preparationData_coefficient,
      ScaledRationalScalarData.coefficients, Fin.append_right, Fin.val_zero]
    exact hD
  have hTdata : R.preparationData (scaledClockSlot M q) (clockBasePoint P x) ≠ 0 := by
    rw [R.preparationData_clock, clockBasePoint_eq, Fin.snoc_last]
    exact ne_of_gt (P.positive_clock x hx.1)
  have hside : Q.side ≠ 0 := by rcases Q.sideSign with h | h <;> rw [h] <;> norm_num
  exact div_ne_zero (div_ne_zero (mul_ne_zero hside (mul_ne_zero (hc _ hLdata) (hc _ hNdata)))
    (hc _ hDdata)) (hc _ hTdata)

#print axioms preparedCoefficientAmplitude_nonzero

end Hilbert16.ScalarSubdivision
