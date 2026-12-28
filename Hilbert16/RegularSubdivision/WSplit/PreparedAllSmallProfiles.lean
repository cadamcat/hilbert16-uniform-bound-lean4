import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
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
import Hilbert16.ScalarSubdivision.AllSmallRationalField
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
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
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Actual ordinary and small profiles in prepared pole charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (parameterBase GloballySubanalyticOn)

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.allSmallOrdinary (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (p : Space a) :
    Space ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) :=
  ordinaryPureData (E.contactCoefficient c) (E.contactPower c) p

def PreparedPoleBand_w.allSmallProfiles (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) : ScalarProfiles a :=
  appendScalarProfiles (pureTimeProfiles (E.contactCoefficient c) (E.contactPower c))
    (appendScalarProfiles (E.numeratorProfiles c r) (E.poleProfiles c large))

theorem PreparedPoleBand_w.contactPure_values (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (p : Space a) (τ : ℝ) :
    (fun k => E.contactCoefficient c k p * Real.rpow τ (E.contactPower c k : ℝ)) =
      Fin.append (preparationArguments (E.preparation.prepared c) p τ)
        (Fin.append (E.directionPure c false p τ) (E.directionPure c true p τ)) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [PreparedPoleBand_w.contactCoefficient, PreparedPoleBand_w.contactPower,
      preparationArguments, Fin.append_left]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [PreparedPoleBand_w.contactCoefficient, PreparedPoleBand_w.contactPower,
        PreparedPoleBand_w.directionPure, Fin.append_right, Fin.append_left]

/-- The actual profile monomials reconstruct the complete old independent
rational input, including both direction coordinates.
Source: 09-subdivision.tex:180–194,233–254. -/
def PreparedPoleBand_w.AllSmallInputIdentity (E : PreparedPoleBand_w f F j i earlier) : Prop :=
  ∀ (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) (τ u : ℝ),
    splitArgumentMap (E.contactPower c) (Fin.append (E.allSmallOrdinary c p)
      ((E.allSmallProfiles c r large).value p τ u)) = E.correctionInput c r large p τ u

theorem PreparedPoleBand_w.allSmallInput_identity (E : PreparedPoleBand_w f F j i earlier) :
    E.AllSmallInputIdentity := by
  intro c r large p τ u
  dsimp only [PreparedPoleBand_w.allSmallProfiles, appendScalarProfiles, ScalarProfiles.value,
    pureTimeProfiles, PreparedPoleBand_w.correctionInput, correctionArguments,
    PreparedPoleBand_w.numeratorProfiles, Hilbert16.ScalarSubdivision.numeratorProfiles,
    PreparedPoleBand_w.poleProfiles, Hilbert16.ScalarSubdivision.poleProfiles]
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [splitArgumentMap, reconstructPureArguments, PreparedPoleBand_w.allSmallOrdinary,
      ordinaryPureData, Fin.append_left, Fin.append_right]
    have hp := congrFun (E.contactPure_values c p τ) k
    by_cases h : E.contactPower c k = 0
    · simpa only [h, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        mul_one, Fin.append_left] using hp
    · simpa only [h, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        mul_one, Fin.append_left, ScalarProfiles.value] using hp
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [splitArgumentMap, Fin.append_right, Fin.append_left, ScalarProfiles.value]

theorem PreparedPoleBand_w.allSmallOrdinary_definable (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (k : Fin ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))) :
    GloballySubanalyticOn (parameterBase (E.preparation.cell c)) (fun p => E.allSmallOrdinary c p k) := by
  have hb := E.contactCoefficient_definable c k
  by_cases h : E.contactPower c k = 0
  · simpa only [PreparedPoleBand_w.allSmallOrdinary, ordinaryPureData, h, ↓reduceIte] using hb
  · have hz : GloballySubanalyticOn (parameterBase (E.preparation.cell c)) (fun _ => (0 : ℝ)) := by
      simpa using globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain hb)
        (0 : MvPolynomial (Fin a) ℝ)
    simpa only [PreparedPoleBand_w.allSmallOrdinary, ordinaryPureData, h, ↓reduceIte] using hz

theorem PreparedPoleBand_w.allSmallProfiles_small (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) (τ u : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ k, E.contactPower c k ≠ 0 →
      |E.contactCoefficient c k p * Real.rpow τ (E.contactPower c k : ℝ)| < δ)
    (hnum : ∀ k, |(E.numeratorProfiles c r).value p τ u k| < δ)
    (hpole : ∀ k, |(E.poleProfiles c large).value p τ u k| < δ) :
    ‖(E.allSmallProfiles c r large).value p τ u‖ < δ := by
  have ht := pureTimeProfiles_small (E.contactCoefficient c) (E.contactPower c) p τ u hδ hsmall
  simp only [PreparedPoleBand_w.allSmallProfiles, appendScalarProfiles_value]
  simp only [appendScalarProfiles]
  apply (pi_norm_lt_iff hδ).mpr
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using (norm_le_pi_norm
      ((pureTimeProfiles (E.contactCoefficient c) (E.contactPower c)).value p τ u) k).trans_lt ht
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_right, Fin.append_left, Real.norm_eq_abs] using hnum k
    · simpa only [Fin.append_right, Real.norm_eq_abs] using hpole k

variable {d : ℕ} {A : PolynomialFieldFamily d a}

/-- The actual ordinary tuple lies in one compact box, independently of
the all-small tolerance and final far factor.
Source: 09-subdivision.tex:180–194,254–269. -/
theorem PreparedPoleBand_w.allSmallOrdinary_bound (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      E.allSmallOrdinary c.val (fun l => x (Fin.castAdd 2 l)) ∈
        pureArgumentBox (E.preparation.prepared c.val).argumentCount (F.degree j.val) K := by
  obtain ⟨K, hK, hb⟩ := E.contactArguments_bound P
  refine ⟨K, hK, fun c x hx k => ?_⟩
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [PreparedPoleBand_w.allSmallOrdinary, ordinaryPureData, PreparedPoleBand_w.contactCoefficient,
      PreparedPoleBand_w.contactPower, pureArgumentBound, Fin.append_left]
    change |if Q.argumentExponent k = 0 then Q.argumentCoefficient k p else 0| ≤ 1
    by_cases h : Q.argumentExponent k = 0
    · have harg := preparedClockPiece_bounded_arguments P
        (E.preparation.definableCell c.val) c.property Q x hx k
      simpa only [h, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, ↓reduceIte, p] using harg
    · simp only [h, ↓reduceIte, abs_zero, zero_le_one]
  · simp only [PreparedPoleBand_w.allSmallOrdinary, ordinaryPureData, pureArgumentBound, Fin.append_right]
    change |if E.contactPower c.val (Fin.natAdd Q.argumentCount k) = 0 then
      E.contactCoefficient c.val (Fin.natAdd Q.argumentCount k) p else 0| ≤ K
    by_cases h : E.contactPower c.val (Fin.natAdd Q.argumentCount k) = 0
    · have harg := hb c (Fin.natAdd Q.argumentCount k) x hx
      simpa only [timeArgumentWeight, h, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        mul_one, ↓reduceIte, p] using harg
    · simpa only [h, ↓reduceIte, abs_zero] using zero_le_one.trans hK

#print axioms PreparedPoleBand_w.contactPure_values
#print axioms PreparedPoleBand_w.allSmallInput_identity
#print axioms PreparedPoleBand_w.allSmallOrdinary_definable
#print axioms PreparedPoleBand_w.allSmallProfiles_small
#print axioms PreparedPoleBand_w.allSmallOrdinary_bound

end Hilbert16.ScalarSubdivision
