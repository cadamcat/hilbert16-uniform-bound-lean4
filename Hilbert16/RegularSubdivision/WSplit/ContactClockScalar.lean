import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedContactInput
import Hilbert16.RegularSubdivision.WSplit.PreparedContactScalar
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactClockScalar
import Hilbert16.ScalarSubdivision.ContactRationalField
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedContactScalar
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedClock
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact rational fields in actual physical contact-clock charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The scalar field of the actual contact chart has leading clock
power one, with its old prefactor and every unit retained exactly.
Source: 09-subdivision.tex:130–146,233–254. -/
theorem PreparedPoleBand_w.contactClock_scalar_identity (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c).unit)
    (C : RationalCorrectionData (poleBandDataCount_w f F j m) (Finset.univ.erase r).card (F.degree j.val))
    (denominator oldClock : Fin (poleBandDataCount_w f F j m))
    (P : ScalarIdentityPiece A) {B : Set (Space a)} {baseline : Space a → ℝ}
    (hbaseline : GloballySubanalyticOn B baseline) (η : ℝ)
    (p : Space a) {θ : ℝ} (ht : 0 < baseline p) (hθ : 0 < θ)
    (u amplitude power : ℝ) (statePower : ℤ)
    (hscalar : (P.scalar p (baseline p + θ, u) : ℂ) =
      (amplitude : ℂ) * (Real.rpow (baseline p + θ) power : ℂ) * (u : ℂ) ^ statePower *
        rationalPrefactorFunction V C denominator oldClock
          (complexify (E.correctionInput c r large p (baseline p + θ) u))) :
    ((contactClockPiece P hbaseline η).scalar p (θ, u) : ℂ) =
      (amplitude * Real.rpow (baseline p) (power - 1) : ℝ) * (θ : ℂ) * (u : ℂ) ^ statePower *
        contactRationalPrefactorFunction V C denominator oldClock power
          (fun k => (E.contactPower c k : ℝ))
          (fun k => ((E.mixedProfiles c r large).clockPower k : ℝ))
          (complexify (E.contactInput c r large baseline p θ u)) := by
  have hclock := clockChangePiece_scalar P baseline (Or.inl rfl)
    (contactClockDomain P hbaseline η) p (baseline p + θ, u)
  simp only [signedClock, one_mul, add_sub_cancel_left] at hclock
  change (contactClockPiece P hbaseline η).scalar p (θ, u) =
    θ / (baseline p + θ) * P.scalar p (baseline p + θ, u) at hclock
  rw [hclock, Complex.ofReal_mul, hscalar, Complex.ofReal_div, Complex.ofReal_add]
  exact E.contact_rational_field_identity c r large V C denominator oldClock baseline p ht hθ
    u amplitude power statePower

#print axioms PreparedPoleBand_w.contactClock_scalar_identity

end Hilbert16.ScalarSubdivision
