import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.ContactRationalField
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedContactInput
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact rational scalar prefactors in the contact clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool} {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.contactRationalPrefactor_value (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c).unit)
    (C : RationalCorrectionData (poleBandDataCount f F j m) (Finset.univ.erase r).card (F.degree j.val))
    (denominator oldClock : Fin (poleBandDataCount f F j m))
    (baseline : Space a → ℝ) (p : Space a) {θ : ℝ} (ht : 0 < baseline p) (hθ : 0 < θ)
    (u power : ℝ) :
    contactRationalPrefactorFunction V C denominator oldClock power
      (fun k => (E.contactPower c k : ℝ)) (fun k => ((E.mixedProfiles c r large).clockPower k : ℝ))
      (complexify (E.contactInput c r large baseline p θ u)) =
        (Real.rpow (1 + θ / baseline p) (power - 1) : ℂ) *
          rationalPrefactorFunction V C denominator oldClock
            (complexify (E.correctionInput c r large p (baseline p + θ) u)) := by
  have harg : contactArgument
      ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))
      (E.mixedProfiles c r large).count (complexify (E.contactInput c r large baseline p θ u)) =
        ((θ / baseline p : ℝ) : ℂ) := congrArg Complex.ofReal (E.contactInput_argument c r large baseline p θ u)
  have hpower := (congrArg (contactComplexPower (power - 1)) harg).trans
    (contactComplexPower_real (power - 1) (θ / baseline p) (by positivity))
  exact congrArg₂ (fun z w : ℂ => z * w) hpower
    (congrArg (rationalPrefactorFunction V C denominator oldClock)
      (E.contactInput_complex_identity c r large baseline p ht hθ u))

/-- The actual rational correction and every old unit survive the
contact-clock multiplication exactly. The leading time exponent is one.
Source: 09-subdivision.tex:130–146,233–254. -/
theorem PreparedPoleBand.contact_rational_field_identity (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c).unit)
    (C : RationalCorrectionData (poleBandDataCount f F j m) (Finset.univ.erase r).card (F.degree j.val))
    (denominator oldClock : Fin (poleBandDataCount f F j m))
    (baseline : Space a → ℝ) (p : Space a) {θ : ℝ} (ht : 0 < baseline p) (hθ : 0 < θ)
    (u amplitude power : ℝ) (statePower : ℤ) :
    (θ / (baseline p + θ) : ℂ) *
      ((amplitude : ℂ) * (Real.rpow (baseline p + θ) power : ℂ) * (u : ℂ) ^ statePower *
        rationalPrefactorFunction V C denominator oldClock
          (complexify (E.correctionInput c r large p (baseline p + θ) u))) =
      (amplitude * Real.rpow (baseline p) (power - 1) : ℝ) * (θ : ℂ) * (u : ℂ) ^ statePower *
        contactRationalPrefactorFunction V C denominator oldClock power
          (fun k => (E.contactPower c k : ℝ)) (fun k => ((E.mixedProfiles c r large).clockPower k : ℝ))
          (complexify (E.contactInput c r large baseline p θ u)) := by
  rw [E.contactRationalPrefactor_value c r large V C denominator oldClock baseline p ht hθ u power]
  have hclock := contact_power_identity ht hθ amplitude power
  calc
    _ = ((θ / (baseline p + θ) * (amplitude * Real.rpow (baseline p + θ) power) : ℝ) : ℂ) *
        (u : ℂ) ^ statePower * rationalPrefactorFunction V C denominator oldClock
          (complexify (E.correctionInput c r large p (baseline p + θ) u)) := by
      push_cast
      ring
    _ = _ := by rw [hclock]; push_cast; ring

#print axioms PreparedPoleBand.contactRationalPrefactor_value
#print axioms PreparedPoleBand.contact_rational_field_identity

end Hilbert16.ScalarSubdivision
