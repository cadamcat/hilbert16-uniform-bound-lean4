import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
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
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PhysicalRealPoleFactors
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleRatioProfiles
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedPoleDirections
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalCorrectionCoordinates
import Hilbert16.ScalarSubdivision.RationalCorrectionField
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact independent rational corrections on prepared physical charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def poleBandCorrectionData_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F) (m : ℕ)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (R T : Finset (Fin (F.degree j.val))) :
    RationalCorrectionData (poleBandDataCount_w f F j m) (Finset.univ.erase r).card (F.degree j.val) where
  leading := poleBandCoefficientSlot_w f F j m r
  numerator k := poleBandCoefficientSlot_w f F j m (nonleadingIndex r k)
  modulus k := poleBandRadiusSlot_w f F j m (Sum.inl k)
  directionReal k := poleBandDirectionSlot_w f F j m k false
  directionImag k := poleBandDirectionSlot_w f F j m k true
  large := large
  realPoles := R
  upperPoles := T

def PreparedPoleBand_w.directionPure (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (imaginary : Bool) (p : Space a) (τ : ℝ) : Space (F.degree j.val) :=
  let Q := E.preparation.prepared c
  fun k => Q.coefficient (poleBandDirectionSlot_w f F j m k imaginary) p *
    Real.rpow τ (Q.exponent (poleBandDirectionSlot_w f F j m k imaginary) : ℝ)

def PreparedPoleBand_w.correctionInput (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) (τ u : ℝ) :
    Space ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val) +
      ((Finset.univ.erase r).card + F.degree j.val)) :=
  correctionArguments (preparationArguments (E.preparation.prepared c) p τ)
    (E.directionPure c false p τ) (E.directionPure c true p τ)
    ((E.numeratorProfiles c r).value p τ u) ((E.poleProfiles c large).value p τ u)

variable {d : ℕ} {A : PolynomialFieldFamily d a}

theorem PreparedPoleBand_w.correctionFormula_representation
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (R T : Finset (Fin (F.degree j.val))) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hp : ∀ k, large k = false → poleBandDisplacement_w F j i k (clockBasePoint P x) ≠ 0) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let Y := preparationArguments Q p τ
    let C := poleBandCorrectionData_w f F j m r large R T
    let ratios := fun k => poleRatio (poleBandDisplacement_w F j i k (clockBasePoint P x))
      (large k) ((P.coordinate x).2 : ℂ)
    rationalCorrectionFormula C (fun k => Q.unit k Y)
      (E.directionPure c.val false p τ) (E.directionPure c.val true p τ)
      ((E.numeratorProfiles c.val r).value p τ (P.coordinate x).2)
      ((E.poleProfiles c.val large).value p τ (P.coordinate x).2) =
      (1 + numeratorCorrection (fun k => poleBandCoefficients_w f F j i k (clockBasePoint P x))
        r (P.coordinate x).2) *
      ((∏ k ∈ R, (1 - (ratios k).re)⁻¹) *
        (∏ k ∈ T, ((1 - (ratios k).re) ^ 2 + (ratios k).im ^ 2)⁻¹)) := by
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
  let Y := preparationArguments Q p τ
  let C := poleBandCorrectionData_w f F j m r large R T
  let X := (E.numeratorProfiles c.val r).value p τ (P.coordinate x).2
  let Z := (E.poleProfiles c.val large).value p τ (P.coordinate x).2
  let ratios := fun k => poleRatio (poleBandDisplacement_w F j i k (clockBasePoint P x))
    (large k) ((P.coordinate x).2 : ℂ)
  have hR (k : Fin (F.degree j.val)) : rationalPoleReal C (fun k => Q.unit k Y)
      (E.directionPure c.val false p τ) Z k = (ratios k).re := by
    have h := congrArg Complex.re (E.pole_profile_identity P c large x hx k (hp k))
    rw [poleProfileUnit_mul_re] at h
    have hd := E.direction_representation P c k false x hx
    change (poleDirection (poleBandDisplacement_w F j i k (clockBasePoint P x))).re =
      E.directionPure c.val false p τ k * Q.unit (poleBandDirectionSlot_w f F j m k false) Y at hd
    rw [hd] at h
    exact h.symm
  have hI (k : Fin (F.degree j.val)) : rationalPoleImag C (fun k => Q.unit k Y)
      (E.directionPure c.val true p τ) Z k = (ratios k).im := by
    have h := congrArg Complex.im (E.pole_profile_identity P c large x hx k (hp k))
    rw [poleProfileUnit_mul_im] at h
    have hd := E.direction_representation P c k true x hx
    change (poleDirection (poleBandDisplacement_w F j i k (clockBasePoint P x))).im =
      E.directionPure c.val true p τ k * Q.unit (poleBandDirectionSlot_w f F j m k true) Y at hd
    rw [hd] at h
    exact h.symm
  have hX (k : Fin (Finset.univ.erase r).card) :
      X k * (Q.unit (C.numerator k) Y / Q.unit C.leading Y) =
        numeratorRatio (fun l => poleBandCoefficients_w f F j i l (clockBasePoint P x))
          r (nonleadingIndex r k) (P.coordinate x).2 :=
    (E.numerator_profile_identity P c r x hx k).symm
  change rationalCorrectionFormula C (fun k => Q.unit k Y)
    (E.directionPure c.val false p τ) (E.directionPure c.val true p τ) X Z = _
  unfold rationalCorrectionFormula
  simp_rw [hR, hI, hX]
  rw [← numeratorCorrection_eq_nonleading_sum]
  rfl

/-- Evaluation of the independent bounded-field formula recovers the
actual numerator correction and conjugate-grouped pole reciprocal.
Source: 09-subdivision.tex:223–254. -/
theorem PreparedPoleBand_w.correctionFunction_representation
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation)
    (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (R T : Finset (Fin (F.degree j.val))) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hp : ∀ k, large k = false → poleBandDisplacement_w F j i k (clockBasePoint P x) ≠ 0)
    (hgroup : poleReciprocalUnit (fun k => poleBandDisplacement_w F j i k (clockBasePoint P x))
      large ((P.coordinate x).2 : ℂ) =
      (((∏ k ∈ R, (1 - (poleRatio (poleBandDisplacement_w F j i k (clockBasePoint P x))
          (large k) ((P.coordinate x).2 : ℂ)).re)⁻¹) *
        (∏ k ∈ T, ((1 - (poleRatio (poleBandDisplacement_w F j i k (clockBasePoint P x))
          (large k) ((P.coordinate x).2 : ℂ)).re) ^ 2 +
          (poleRatio (poleBandDisplacement_w F j i k (clockBasePoint P x))
            (large k) ((P.coordinate x).2 : ℂ)).im ^ 2)⁻¹) : ℝ) : ℂ)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    rationalCorrectionFunction V (poleBandCorrectionData_w f F j m r large R T)
      (complexify (E.correctionInput c.val r large p τ (P.coordinate x).2)) =
      (1 + (numeratorCorrection (fun k => poleBandCoefficients_w f F j i k (clockBasePoint P x))
        r (P.coordinate x).2 : ℂ)) *
        poleReciprocalUnit (fun k => poleBandDisplacement_w F j i k (clockBasePoint P x))
          large ((P.coordinate x).2 : ℂ) := by
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
  let Z := E.correctionInput c.val r large p τ (P.coordinate x).2
  have hb := correctionArguments_blocks (preparationArguments Q p τ)
    (E.directionPure c.val false p τ) (E.directionPure c.val true p τ)
    ((E.numeratorProfiles c.val r).value p τ (P.coordinate x).2)
    ((E.poleProfiles c.val large).value p τ (P.coordinate x).2)
  have hY : correctionUnitArguments (complexify Z) ∈ V.domain := by
    have heq : correctionUnitArguments (complexify Z) = complexify (preparationArguments Q p τ) := by
      ext k
      simp only [Z, PreparedPoleBand_w.correctionInput, correctionArguments, correctionUnitArguments,
        complexify, Fin.append_left]
      rfl
    rw [heq]
    exact V.cube ⟨_, preparedClockPiece_bounded_arguments P
      (E.preparation.definableCell c.val) c.property Q x hx, rfl⟩
  have h := rationalCorrectionFunction_real V (poleBandCorrectionData_w f F j m r large R T) Z hY
  change rationalCorrectionFunction V (poleBandCorrectionData_w f F j m r large R T)
    (complexify Z) = _
  have hbY : correctionUnitArguments Z = preparationArguments Q p τ := hb.1
  have hbR : correctionDirectionReal Z = E.directionPure c.val false p τ := hb.2.1
  have hbI : correctionDirectionImag Z = E.directionPure c.val true p τ := hb.2.2.1
  have hbX : correctionNumeratorArguments Z =
      (E.numeratorProfiles c.val r).value p τ (P.coordinate x).2 := hb.2.2.2.1
  have hbP : correctionPoleArguments Z =
      (E.poleProfiles c.val large).value p τ (P.coordinate x).2 := hb.2.2.2.2
  rw [hbY, hbR, hbI, hbX, hbP] at h
  rw [E.correctionFormula_representation P c r large R T x hx hp,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, ← hgroup] at h
  exact h

#print axioms PreparedPoleBand_w.correctionFormula_representation
#print axioms PreparedPoleBand_w.correctionFunction_representation

end Hilbert16.ScalarSubdivision
