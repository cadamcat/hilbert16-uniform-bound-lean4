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
import Hilbert16.RegularSubdivision.WSplit.PreparedContactInput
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
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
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
import Hilbert16.ScalarSubdivision.PreparedContactInput
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Definability of contact baseline and profile coefficients -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool} {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.mixedProfiles_coefficient_definable (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (k : Fin (E.mixedProfiles c r large).count) :
    GloballySubanalyticOn (parameterBase (E.preparation.cell c))
      ((E.mixedProfiles c r large).coefficient k) := by
  let Q := E.preparation.prepared c
  dsimp only [PreparedPoleBand_w.mixedProfiles, appendScalarProfiles,
    PreparedPoleBand_w.numeratorProfiles, Hilbert16.ScalarSubdivision.numeratorProfiles,
    PreparedPoleBand_w.poleProfiles, Hilbert16.ScalarSubdivision.poleProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.append_left]
    exact globallySubanalyticOn_div (Q.coefficientDefinable
      (poleBandCoefficientSlot_w f F j m (nonleadingIndex r k)))
        (Q.coefficientDefinable (poleBandCoefficientSlot_w f F j m r))
  · cases h : large k
    · simp only [Fin.append_right, h, Bool.false_eq_true, ↓reduceIte]
      exact globallySubanalyticOn_inv (Q.coefficientDefinable (poleBandRadiusSlot_w f F j m (Sum.inl k)))
    · simp only [Fin.append_right, h, ↓reduceIte]
      exact Q.coefficientDefinable (poleBandRadiusSlot_w f F j m (Sum.inl k))

theorem PreparedPoleBand_w.contactBaselineData_definable
    {n : ℕ} {B : Set (Space n)} (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (baseline : Space a → ℝ) (parameter : Space n → Space a)
    (hcoeff : ∀ k, GloballySubanalyticOn B (fun x => E.contactCoefficient c k (parameter x)))
    (ht : GloballySubanalyticOn B (fun x => baseline (parameter x)))
    (hnonneg : ∀ x ∈ B, 0 ≤ baseline (parameter x))
    (k : Fin ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))) :
    GloballySubanalyticOn B (fun x => E.contactBaselineData c baseline (parameter x) k) :=
  globallySubanalyticOn_mul (hcoeff k) (globallySubanalyticOn_rpow_rat ht hnonneg (E.contactPower c k))

#print axioms PreparedPoleBand_w.mixedProfiles_coefficient_definable
#print axioms PreparedPoleBand_w.contactBaselineData_definable

end Hilbert16.ScalarSubdivision
