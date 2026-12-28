import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.ConjugatePoleLabels
import Hilbert16.ScalarSubdivision.ConjugatePoleMultisets
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.GroupedPoleFactors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PhysicalRealPoleFactors
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Real normalized pole factors on actual physical far pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem poleBandDisplacement_multiset_conjugate_w (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val) :
    (poleTupleMultiset (fun k => poleBandDisplacement_w F j i k v)).map (starRingEnd ℂ) =
      poleTupleMultiset (fun k => poleBandDisplacement_w F j i k v) := by
  have h := conjugate_multiset_map (poleTupleMultiset (fun k => F.pole j.val k v))
    (F.poleMultiset_conjugate j.val v hv)
    (signedPoleTranslation ((regularPoleBandCenters_w F j).center i.1 v) (stateSign i.2))
    (signedPoleTranslation_conjugate _ _)
  simpa only [poleTupleMultiset, Multiset.map_map, Function.comp_def,
    poleBandDisplacement_w, signedPoleTranslation] using h

/-- Both the nonzero denominator prefactor and its reciprocal unit are
real on the actual far domain, including all multiplicities and zero poles.
Source: 09-subdivision.tex:223–254. -/
theorem PreparedPoleBand_w.far_pole_factors_real (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      let v := clockBasePoint P x
      let poles := fun k => poleBandDisplacement_w F j i k v
      let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
      (((fiberPolynomial_w g v).leadingCoeff : ℂ) * (stateSign i.2 : ℂ) ^ F.degree j.val *
        poleAmplitude poles large).im = 0 ∧
        (poleReciprocalUnit poles large ((P.coordinate x).2 : ℂ)).im = 0 := by
  obtain ⟨K, hK, hdata⟩ := E.far_pole_extraction_data P hpos
  refine ⟨K, hK, fun c H hHK b x hx => ?_⟩
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hHpos : 0 < H := hKpos.trans hHK
  have hsmall : K / H < 1 := (div_lt_one hHpos).mpr hHK
  have hbase : clockBasePoint P x ∈ F.base j.val :=
    E.strata.subset _ (E.preparation.subset c.val hx.1.2)
  have hs := poleBandDisplacement_multiset_conjugate_w F j i (clockBasePoint P x) hbase
  have hp := fun k => (hdata c H hHK b x hx k).1
  have hr := fun k => (hdata c H hHK b x hx k).2
  have ha := poleAmplitude_real _ _ hs (hpos x hx.1.1) hsmall hp hr
  constructor
  · rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.mul_im, Complex.ofReal_im, ha, mul_zero, zero_mul, add_zero]
  · exact poleReciprocalUnit_real _ _ hs (hpos x hx.1.1) hsmall hp hr

/-- Fixed half-plane index sets give an exact real rational formula for
the normalized reciprocal denominator on every physical far piece.
Source: 09-subdivision.tex:223–254. -/
theorem PreparedPoleBand_w.far_grouped_reciprocal (E : PreparedPoleBand_w f F j i earlier)
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      let poles := fun k => poleBandDisplacement_w F j i k (clockBasePoint P x)
      let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
      let R := fun k => poleRatio (poles k) (large k) ((P.coordinate x).2 : ℂ)
      poleReciprocalUnit poles large ((P.coordinate x).2 : ℂ) =
        (((∏ k ∈ G.realIndices, (1 - (R k).re)⁻¹) *
          (∏ k ∈ G.upperIndices, ((1 - (R k).re) ^ 2 + (R k).im ^ 2)⁻¹) : ℝ) : ℂ) := by
  obtain ⟨K, hK, hdata⟩ := E.far_pole_extraction_data P hpos
  refine ⟨K, hK, fun c H hHK b x hx => ?_⟩
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hHpos : 0 < H := hKpos.trans hHK
  have hbase : clockBasePoint P x ∈ F.base j.val :=
    E.strata.subset _ (E.preparation.subset c.val hx.1.2)
  exact G.far_reciprocal_formula (clockBasePoint P x) hbase
    (F.poleMultiset_conjugate j.val _ hbase) _ _ _ (hpos x hx.1.1)
    ((div_lt_one hHpos).mpr hHK) (fun k => (hdata c H hHK b x hx k).1)
    (fun k => (hdata c H hHK b x hx k).2)

#print axioms poleBandDisplacement_multiset_conjugate_w
#print axioms PreparedPoleBand_w.far_pole_factors_real
#print axioms PreparedPoleBand_w.far_grouped_reciprocal

end Hilbert16.ScalarSubdivision
