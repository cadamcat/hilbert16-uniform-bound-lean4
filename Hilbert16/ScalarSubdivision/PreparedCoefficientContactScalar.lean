import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedClock
/-! # Exact coefficient monomials in physical contact-clock charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

/-- The physical contact-clock multiplier changes the leading time
exponent to one while preserving the complete coefficient correction.
Source: 09-subdivision.tex:130–146,467–477. -/
theorem preparedCoefficientContact_scalar_identity (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) (T : ScalarIdentityPiece A)
    {B : Set (Space a)} {baseline : Space a → ℝ}
    (hbaseline : GloballySubanalyticOn B baseline) (η : ℝ)
    (p : Space a) {θ : ℝ} (ht : 0 < baseline p) (hθ : 0 < θ)
    (u amplitude power : ℝ) (statePower : ℤ)
    (hscalar : T.scalar p (baseline p + θ, u) =
      amplitude * Real.rpow (baseline p + θ) power * u ^ statePower *
        (coefficientRationalFunction E (scaledCoefficientCorrectionData M q r)
          (complexify (preparedCoefficientCorrectionInput R Q r p (baseline p + θ) u))).re) :
    (contactClockPiece T hbaseline η).scalar p (θ, u) =
      (amplitude * Real.rpow (baseline p) (power - 1)) * θ * u ^ statePower *
        (coefficientContactFunction E (scaledCoefficientCorrectionData M q r) power
          (fun k => (Q.argumentExponent k : ℝ))
          (fun k => ((preparedCoefficientMixedProfiles R Q r).clockPower k : ℝ))
          (complexify (preparedCoefficientContactInput R Q r baseline p θ u))).re := by
  have hclock := clockChangePiece_scalar T baseline (Or.inl rfl)
    (contactClockDomain T hbaseline η) p (baseline p + θ, u)
  simp only [signedClock, one_mul, add_sub_cancel_left] at hclock
  change (contactClockPiece T hbaseline η).scalar p (θ, u) =
    θ / (baseline p + θ) * T.scalar p (baseline p + θ, u) at hclock
  have hvalue := congrArg Complex.re
    (preparedCoefficientContactFunction_value R Q E r baseline p ht hθ u power)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hvalue
  rw [hclock, hscalar, hvalue]
  calc
    _ = (θ / (baseline p + θ) * (amplitude * Real.rpow (baseline p + θ) power)) *
        u ^ statePower * (coefficientRationalFunction E (scaledCoefficientCorrectionData M q r)
          (complexify (preparedCoefficientCorrectionInput R Q r p (baseline p + θ) u))).re := by ring
    _ = _ := by rw [contact_power_identity ht hθ]; ring

#print axioms preparedCoefficientContact_scalar_identity

end Hilbert16.ScalarSubdivision
