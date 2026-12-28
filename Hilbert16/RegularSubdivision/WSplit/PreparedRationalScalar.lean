import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.FarLeadingFactors
import Hilbert16.RegularSubdivision.WSplit.FarRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PolePrefactorData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedEarlierData
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedPrefactorData
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.RationalPoleFactors
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FarRationalCorrection
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedLeadingPrefactor
import Hilbert16.ScalarSubdivision.PreparedPrefactorData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalScalar
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalCorrectionField
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact rational scalar fields with all prepared clock units -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.rationalAmplitude
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) : ℝ :=
  let Q := E.preparation.prepared c
  Q.side * Q.coefficient (poleBandCoefficientSlot_w f F j _ r) p /
    Q.coefficient (poleBandDenominatorSlot_w f F j m large) p /
      Q.coefficient (poleBandOldClockSlot_w f F j m) p

def PreparedPoleBand_w.rationalClockPower
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) : ℚ :=
  let Q := E.preparation.prepared c
  1 + Q.exponent (poleBandCoefficientSlot_w f F j _ r) -
    Q.exponent (poleBandDenominatorSlot_w f F j m large) - Q.exponent (poleBandOldClockSlot_w f F j m)

/-- The full physical scalar, after recentering the Euler clock, has
an exact independent analytic prefactor. The denominator and old-clock
units remain in that prefactor. Source: 09-subdivision.tex:78–105,233–254. -/
theorem PreparedPoleBand_w.rational_scalar_identity
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (R T : Finset (Fin (F.degree j.val))) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hu : (P.coordinate x).2 ≠ 0)
    (hr : poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0)
    (hp : ∀ k, large k = false → poleBandDisplacement_w F j i k (clockBasePoint P x) ≠ 0)
    (hB : poleBandPrefactor_w F j i large (clockBasePoint P x) =
      ((poleBandPrefactor_w F j i large (clockBasePoint P x)).re : ℂ))
    (hscalar : P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
      (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
        (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
          ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
            (P.coordinate x).2)
    (hcorr : let Q := E.preparation.prepared c.val
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
      rationalCorrectionFunction V (poleBandCorrectionData_w f F j _ r large R T)
        (complexify (E.correctionInput c.val r large (fun l => x (Fin.castAdd 2 l)) τ
          (P.coordinate x).2)) =
        (1 + (numeratorCorrection (fun k => poleBandCoefficients_w f F j i k (clockBasePoint P x))
          r (P.coordinate x).2 : ℂ)) *
          poleReciprocalUnit (fun k => poleBandDisplacement_w F j i k (clockBasePoint P x))
            large ((P.coordinate x).2 : ℂ)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let P' := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
    let τ := (P'.coordinate x).1
    (P'.scalar p (P'.coordinate x) : ℂ) =
      (E.rationalAmplitude c.val r large p : ℂ) *
        (Real.rpow τ (E.rationalClockPower c.val r large : ℝ) : ℂ) *
        ((P.coordinate x).2 : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
        rationalPrefactorFunction V (poleBandCorrectionData_w f F j _ r large R T)
          (poleBandDenominatorSlot_w f F j m large) (poleBandOldClockSlot_w f F j m)
          (complexify (E.correctionInput c.val r large p τ (P.coordinate x).2)) := by
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let P' := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  let τ := (P'.coordinate x).1
  let Y := preparationArguments Q p τ
  let Z := E.correctionInput c.val r large p τ (P.coordinate x).2
  let C := poleBandCorrectionData_w f F j (poleBandPrefactorCount_w F j + (1 + m)) r large R T
  let den := poleBandDenominatorSlot_w f F j m large
  let old := poleBandOldClockSlot_w f F j m
  let lead := poleBandCoefficientSlot_w f F j (poleBandPrefactorCount_w F j + (1 + m)) r
  have hv : clockBasePoint P x ∈ F.base j.val :=
    E.strata.subset _ (E.preparation.subset c.val hx.2)
  have hrat := poleBand_rational_independent_factorization_w E P c V r large R T x hx hv hu hr hp hcorr
  dsimp only at hrat
  rw [← poleBandPrefactor_eq_w F j i large (clockBasePoint P x) hv, hB] at hrat
  have hY : correctionUnitArguments (complexify Z) = complexify Y := by
    ext k
    simp only [Z, PreparedPoleBand_w.correctionInput, correctionArguments, correctionUnitArguments,
      complexify, Fin.append_left]
    rfl
  have hYdom : correctionUnitArguments (complexify Z) ∈ V.domain := by
    rw [hY]
    exact V.cube ⟨Y, preparedClockPiece_bounded_arguments P
      (E.preparation.definableCell c.val) c.property Q x hx, rfl⟩
  have hunit (k : Fin (poleBandDataCount_w f F j (poleBandPrefactorCount_w F j + (1 + m)))) :
      V.value k (correctionUnitArguments (complexify Z)) = (Q.unit k Y : ℂ) := by
    rw [hY]
    exact V.all_real_eq k Y (hY ▸ hYdom)
  have hmul := preparedClockPiece_scalar_multiplier P (E.preparation.definableCell c.val)
    c.property Q x
  change (P'.scalar p (P'.coordinate x) : ℂ) = _
  rw [hmul, hscalar, Complex.ofReal_mul, hrat]
  have h := prepared_complex_rational_clock_factorization (P'.positive_clock x hx)
    Q.side (Q.coefficient lead p) (Q.coefficient den p) (Q.coefficient old p)
    (Q.unit lead Y) (Q.unit den Y) (Q.unit old Y) (P.coordinate x).1
    (poleBandCoefficients_w f F j i r (clockBasePoint P x))
    (poleBandPrefactor_w F j i large (clockBasePoint P x)).re
    ((P.coordinate x).2 : ℂ) (rationalCorrectionFunction V C (complexify Z))
    (Q.exponent lead) (Q.exponent den) (Q.exponent old) ((r.val : ℤ) - poleStatePower large)
    (E.coefficient_representation P c r x hx) (E.denominator_representation P c large x hx)
    (E.oldClock_representation P c x hx)
  change _ = (E.rationalAmplitude c.val r large p : ℂ) *
    (Real.rpow τ (E.rationalClockPower c.val r large : ℝ) : ℂ) *
    ((P.coordinate x).2 : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
    rationalPrefactorFunction V C den old (complexify Z)
  rw [rationalPrefactorFunction, hunit, hunit, hunit]
  rw [show C.leading = lead from rfl]
  push_cast at h
  dsimp only [PreparedPoleBand_w.rationalAmplitude, PreparedPoleBand_w.rationalClockPower]
  push_cast
  dsimp only [Q, P', τ, lead, den, old] at h ⊢
  convert h using 1 <;> ring

#print axioms PreparedPoleBand_w.rational_scalar_identity

end Hilbert16.ScalarSubdivision
