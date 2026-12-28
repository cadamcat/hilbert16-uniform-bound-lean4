import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.FarLeadingFactors
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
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
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FarRationalCorrection
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalCorrectionField
import Hilbert16.ScalarSubdivision.RationalPoleFactors
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact independent rational fields on physical far pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- On every sufficiently far prepared physical piece, the independent
rational correction evaluates to the exact numerator/pole correction.
Conjugate grouping and zero-pole admissibility follow from the actual
far cuts. Source: 09-subdivision.tex:213–254. -/
theorem PreparedPoleBand_w.far_correctionFunction_representation
    (E : PreparedPoleBand_w f F j i earlier)
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool)
        (r : Fin (max f.totalDegree g.totalDegree + 1))
        (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      let Q := E.preparation.prepared c.val
      let p := fun l => x (Fin.castAdd 2 l)
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
      let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
      rationalCorrectionFunction V
        (poleBandCorrectionData_w f F j m r large G.realIndices G.upperIndices)
        (complexify (E.correctionInput c.val r large p τ (P.coordinate x).2)) =
        (1 + (numeratorCorrection (fun k => poleBandCoefficients_w f F j i k (clockBasePoint P x))
          r (P.coordinate x).2 : ℂ)) *
          poleReciprocalUnit (fun k => poleBandDisplacement_w F j i k (clockBasePoint P x))
            large ((P.coordinate x).2 : ℂ) := by
  obtain ⟨K₁, hK₁, hdata⟩ := E.far_pole_extraction_data P hpos
  obtain ⟨K₂, _, hgroup⟩ := E.far_grouped_reciprocal G P hpos
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun c H hH b r V x hx => ?_⟩
  exact E.correctionFunction_representation P c V r _ G.realIndices G.upperIndices x hx.1
    (fun k => (hdata c H ((le_max_left _ _).trans_lt hH) b x hx k).1)
    (hgroup c H ((le_max_right _ _).trans_lt hH) b x hx)

/-- The translated rational scalar is an exact leading monomial times
the independently holomorphic correction; no asymptotic replacement is
made. Source: 09-subdivision.tex:223–254. -/
theorem poleBand_rational_independent_factorization_w
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation)
    (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (R T : Finset (Fin (F.degree j.val))) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hv : clockBasePoint P x ∈ F.base j.val) (hu : (P.coordinate x).2 ≠ 0)
    (hr : poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0)
    (hp : ∀ k, large k = false → poleBandDisplacement_w F j i k (clockBasePoint P x) ≠ 0)
    (hcorr : let Q := E.preparation.prepared c.val
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
      rationalCorrectionFunction V (poleBandCorrectionData_w f F j m r large R T)
        (complexify (E.correctionInput c.val r large (fun l => x (Fin.castAdd 2 l)) τ (P.coordinate x).2)) =
        (1 + (numeratorCorrection (fun k => poleBandCoefficients_w f F j i k (clockBasePoint P x))
          r (P.coordinate x).2 : ℂ)) *
          poleReciprocalUnit (fun k => poleBandDisplacement_w F j i k (clockBasePoint P x))
            large ((P.coordinate x).2 : ℂ)) :
    let v := clockBasePoint P x
    let u := (P.coordinate x).2
    let Q := E.preparation.prepared c.val
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let B := ((fiberPolynomial_w g v).leadingCoeff : ℂ) * (stateSign i.2 : ℂ) ^ F.degree j.val *
      poleAmplitude (fun k => poleBandDisplacement_w F j i k v) large
    (((poleBandNumerator_w f F j i v).eval u /
      (translatedPolynomial (fiberPolynomial_w g v)
        ((regularPoleBandCenters_w F j).center i.1 v) (stateSign i.2)).eval u : ℝ) : ℂ) =
      (poleBandCoefficients_w f F j i r v : ℂ) * B⁻¹ *
        (u : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
        rationalCorrectionFunction V (poleBandCorrectionData_w f F j m r large R T)
          (complexify (E.correctionInput c.val r large (fun l => x (Fin.castAdd 2 l)) τ u)) := by
  dsimp only
  rw [hcorr, poleBand_rational_leading_factorization_w f F j i (clockBasePoint P x) hv r large hu hr hp]
  ring

#print axioms PreparedPoleBand_w.far_correctionFunction_representation
#print axioms poleBand_rational_independent_factorization_w

end Hilbert16.ScalarSubdivision
