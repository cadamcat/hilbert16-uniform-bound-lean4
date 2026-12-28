import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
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
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactProfiles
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
import Hilbert16.ScalarSubdivision.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedContactInput
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact contact-profile inputs on prepared rational charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool} {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.mixedProfiles (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) : ScalarProfiles a :=
  appendScalarProfiles (E.numeratorProfiles c r) (E.poleProfiles c large)

theorem PreparedPoleBand_w.mixedProfiles_state_ne (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (k : Fin (E.mixedProfiles c r large).count) :
    (E.mixedProfiles c r large).statePower k ≠ 0 := by
  dsimp only [PreparedPoleBand_w.mixedProfiles, appendScalarProfiles,
    PreparedPoleBand_w.numeratorProfiles, Hilbert16.ScalarSubdivision.numeratorProfiles,
    PreparedPoleBand_w.poleProfiles, Hilbert16.ScalarSubdivision.poleProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.append_left]
    intro h
    apply nonleadingIndex_ne r k
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp h
  · simp only [Fin.append_right]
    cases h : large k <;> simp [h]

def PreparedPoleBand_w.contactBaselineData (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (baseline : Space a → ℝ) (p : Space a) :
    Space ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) :=
  fun k => E.contactCoefficient c k p * Real.rpow (baseline p) (E.contactPower c k : ℝ)

def PreparedPoleBand_w.contactProfiles (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (baseline : Space a → ℝ) : ScalarProfiles a :=
  appendScalarProfiles (contactClockProfiles baseline)
    (contactMixedProfiles (E.mixedProfiles c r large) baseline (E.mixedProfiles_state_ne c r large))

def PreparedPoleBand_w.contactInput (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (baseline : Space a → ℝ) (p : Space a) (θ u : ℝ) :
    Space (((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) +
      (1 + (E.mixedProfiles c r large).count)) :=
  Fin.append (E.contactBaselineData c baseline p) ((E.contactProfiles c r large baseline).value p θ u)

theorem PreparedPoleBand_w.correctionInput_pure_mixed (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) (τ u : ℝ) :
    E.correctionInput c r large p τ u =
      Fin.append (fun k => E.contactCoefficient c k p * Real.rpow τ (E.contactPower c k : ℝ))
        ((E.mixedProfiles c r large).value p τ u) := by
  unfold PreparedPoleBand_w.correctionInput correctionArguments PreparedPoleBand_w.mixedProfiles
  simp only [appendScalarProfiles_value]
  exact congrArg (fun Y => Fin.append Y
    (Fin.append ((E.numeratorProfiles c r).value p τ u) ((E.poleProfiles c large).value p τ u)))
      (E.contactPure_values c p τ).symm

/-- The independent contact argument map reconstructs the entire old
rational input, including both prepared pole directions.
Source: 09-subdivision.tex:122–146,233–254. -/
theorem PreparedPoleBand_w.contactInput_identity (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (baseline : Space a → ℝ) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (u : ℝ) :
    contactRealArgumentMap (fun k => (E.contactPower c k : ℝ))
      (fun k => ((E.mixedProfiles c r large).clockPower k : ℝ))
      (E.contactInput c r large baseline p θ u) = E.correctionInput c r large p (baseline p + θ) u := by
  exact (contactRealArgumentMap_profiles (E.contactCoefficient c) (E.contactPower c)
    (E.mixedProfiles c r large) baseline (E.mixedProfiles_state_ne c r large) p ht hθ u).trans
      (E.correctionInput_pure_mixed c r large p (baseline p + θ) u).symm

theorem PreparedPoleBand_w.contactInput_argument (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (baseline : Space a → ℝ) (p : Space a) (θ u : ℝ) :
    contactArgument ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))
      (E.mixedProfiles c r large).count (E.contactInput c r large baseline p θ u) = θ / baseline p := by
  dsimp only [PreparedPoleBand_w.contactInput, PreparedPoleBand_w.contactProfiles,
    appendScalarProfiles, contactClockProfiles, contactMixedProfiles]
  simp only [contactArgument, ScalarProfiles.value, Fin.append_left, Fin.append_right,
    Rat.cast_one, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_one, Real.rpow_zero, mul_one]
  ring

theorem PreparedPoleBand_w.contactInput_complex_identity (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (baseline : Space a → ℝ) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (u : ℝ) :
    contactArgumentMap (fun k => (E.contactPower c k : ℝ))
      (fun k => ((E.mixedProfiles c r large).clockPower k : ℝ))
      (complexify (E.contactInput c r large baseline p θ u)) =
        complexify (E.correctionInput c r large p (baseline p + θ) u) := by
  have hp : 0 ≤ 1 + contactArgument
      ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))
      (E.mixedProfiles c r large).count (E.contactInput c r large baseline p θ u) := by
    rw [E.contactInput_argument]
    positivity
  exact (contactArgumentMap_complexify _ _ _ hp).trans
    (congrArg complexify (E.contactInput_identity c r large baseline p ht hθ u))

#print axioms PreparedPoleBand_w.mixedProfiles_state_ne
#print axioms PreparedPoleBand_w.correctionInput_pure_mixed
#print axioms PreparedPoleBand_w.contactInput_identity
#print axioms PreparedPoleBand_w.contactInput_argument
#print axioms PreparedPoleBand_w.contactInput_complex_identity

end Hilbert16.ScalarSubdivision
