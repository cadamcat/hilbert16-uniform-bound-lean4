import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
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
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleCorrectionBounds
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedPoleFactors
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact denominator normalization on actual prepared far pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A uniform far factor gives the exact nonzero denominator prefactor
and bounds for the reciprocal normalized unit and its logarithmic state
derivative on every prepared cell. Source: 09-subdivision.tex:223–254. -/
theorem PreparedPoleBand_w.far_denominator_normalization
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), 2 * K ≤ H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      let v := clockBasePoint P x
      let u := ((P.coordinate x).2 : ℂ)
      let poles := fun k => poleBandDisplacement_w F j i k v
      let label := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
      let B := ((fiberPolynomial_w g v).leadingCoeff : ℂ) *
        (stateSign i.2 : ℂ) ^ F.degree j.val * poleAmplitude poles label
      B ≠ 0 ∧
        (translatedPolynomial (fiberPolynomial_w g v)
          ((regularPoleBandCenters_w F j).center i.1 v) (stateSign i.2)).eval₂ Complex.ofRealHom u =
          B * u ^ poleStatePower label * poleCorrectionProduct poles label u ∧
        ‖poleReciprocalUnit poles label u‖ ≤ (2 : ℝ) ^ F.degree j.val ∧
        ‖poleReciprocalUnit poles label u - 1‖ ≤
          (F.degree j.val : ℝ) * 2 ^ F.degree j.val * (4 * (K / H)) ∧
        ‖u * deriv (poleReciprocalUnit poles label) u‖ ≤
          (F.degree j.val : ℝ) * 2 ^ F.degree j.val * (4 * (K / H)) := by
  obtain ⟨K, hK, hdata⟩ := E.far_pole_extraction_data P hpos
  refine ⟨K, hK, fun c H hH b x hx => ?_⟩
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hHK : K < H := by linarith
  have hHpos : 0 < H := hKpos.trans hHK
  have hu : ((P.coordinate x).2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hpos x hx.1.1)
  have hbase : clockBasePoint P x ∈ F.base j.val :=
    E.strata.subset _ (E.preparation.subset c.val hx.1.2)
  have hp := fun k => (hdata c H hHK b x hx k).1
  have hratio := fun k => (hdata c H hHK b x hx k).2.le
  have hsmall : K / H ≤ 1 / 2 := (div_le_iff₀ hHpos).mpr (by linarith)
  have hb := poleReciprocalUnit_bounds _ _ hu hp (div_pos hKpos hHpos).le hsmall hratio
  have hlead : ((fiberPolynomial_w g (clockBasePoint P x)).leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr (F.nonzero j.val _ hbase)
  have hsign : (stateSign i.2 : ℂ) ≠ 0 := by
    rcases stateSign_sign i.2 with h | h <;> rw [h] <;> norm_num
  exact ⟨mul_ne_zero (mul_ne_zero hlead (pow_ne_zero _ hsign)) (poleAmplitude_ne_zero _ _ hp),
    poleBandDenominator_extracted_w F j i _ hbase _ hu hp, hb⟩

#print axioms PreparedPoleBand_w.far_denominator_normalization

end Hilbert16.ScalarSubdivision
