import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RegularSubdivision.WSplit.PreparedContactScalar
import Hilbert16.ScalarSubdivision.ContactClockScalar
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

end Hilbert16.ScalarSubdivision
