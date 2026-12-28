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
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalScalar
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
import Hilbert16.ScalarSubdivision.FarPreparedScalar
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PhysicalRationalIdentity
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedLeadingPrefactor
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalScalar
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalCorrectionField
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Uniform exact scalar formulas on prepared physical far pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.rationalAmplitude_nonzero
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hr : poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0)
    (hB : (poleBandPrefactor_w F j i large (clockBasePoint P x)).re ≠ 0) :
    E.rationalAmplitude c.val r large (fun l => x (Fin.castAdd 2 l)) ≠ 0 := by
  let Q := E.preparation.prepared c.val
  have hlead : poleBandJointData_w f F j i (poleBandRetainedData_w F j i earlier)
      (poleBandCoefficientSlot_w f F j _ r) (clockBasePoint P x) ≠ 0 := by
    rw [poleBandJointData_coefficient_w]
    exact hr
  have hden : poleBandJointData_w f F j i (poleBandRetainedData_w F j i earlier)
      (poleBandDenominatorSlot_w f F j m large) (clockBasePoint P x) ≠ 0 := by
    rw [poleBandJointData_denominator_w]
    exact hB
  have hold : poleBandJointData_w f F j i (poleBandRetainedData_w F j i earlier)
      (poleBandOldClockSlot_w f F j m) (clockBasePoint P x) ≠ 0 := by
    rw [poleBandJointData_oldClock_w, clockBasePoint_eq, Fin.snoc_last]
    exact ne_of_gt (P.positive_clock x hx.1)
  have h := PreparedFamily.leading_amplitude_nonzero Q _ _ _
    (clockBasePoint P x) hx.2 hlead hden hold
  simpa only [PreparedPoleBand_w.rationalAmplitude, clockBasePoint_eq, Fin.init_snoc] using h

/-- One threshold works simultaneously for every prepared cell, pole
label and active leading coefficient. Its exact scalar formula retains
the complete independent rational prefactor and a nonzero parameter
amplitude. Source: 09-subdivision.tex:213–269. -/
theorem PreparedPoleBand_w.far_rational_scalar_identity
    (E : PreparedPoleBand_w f F j i (poleBandRetainedData_w F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool)
        (r : Fin (max f.totalDegree g.totalDegree + 1))
        (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      poleBandCoefficients_w f F j i r (clockBasePoint P x) ≠ 0 →
      let Q := E.preparation.prepared c.val
      let p := fun l => x (Fin.castAdd 2 l)
      let P' := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
      let τ := (P'.coordinate x).1
      let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
      E.rationalAmplitude c.val r large p ≠ 0 ∧
        (P'.scalar p (P'.coordinate x) : ℂ) =
          (E.rationalAmplitude c.val r large p : ℂ) *
            (Real.rpow τ (E.rationalClockPower c.val r large : ℝ) : ℂ) *
            ((P.coordinate x).2 : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
            rationalPrefactorFunction V (poleBandCorrectionData_w f F j _ r large
              G.realIndices G.upperIndices) (poleBandDenominatorSlot_w f F j m large)
                (poleBandOldClockSlot_w f F j m)
              (complexify (E.correctionInput c.val r large p τ (P.coordinate x).2)) := by
  obtain ⟨K₁, hK₁, hcorr⟩ := E.far_correctionFunction_representation G P hpos
  obtain ⟨K₂, _, hden⟩ := E.far_retained_denominator P hpos
  obtain ⟨K₃, _, hpole⟩ := E.far_pole_extraction_data P hpos
  refine ⟨max K₁ (max K₂ K₃), hK₁.trans (le_max_left _ _), fun c H hH b r V x hx hr => ?_⟩
  have hH₁ : K₁ < H := (le_max_left _ _).trans_lt hH
  have hH₂ : K₂ < H := ((le_max_left K₂ K₃).trans (le_max_right _ _)).trans_lt hH
  have hH₃ : K₃ < H := ((le_max_right K₂ K₃).trans (le_max_right _ _)).trans_lt hH
  have hb := hden c H hH₂ b x hx
  refine ⟨E.rationalAmplitude_nonzero P c r _ x hx.1 hr hb.2, ?_⟩
  exact E.rational_scalar_identity P c V r _ G.realIndices G.upperIndices x hx.1
    (ne_of_gt (hpos x hx.1.1)) hr (fun k => (hpole c H hH₃ b x hx k).1) hb.1
    (hscalar x hx.1.1) (hcorr c H hH₁ b r V x hx)

#print axioms PreparedPoleBand_w.rationalAmplitude_nonzero
#print axioms PreparedPoleBand_w.far_rational_scalar_identity

end Hilbert16.ScalarSubdivision
