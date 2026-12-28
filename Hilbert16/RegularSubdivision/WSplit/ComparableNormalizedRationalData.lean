import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticExtensions
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientDefinability
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientNormalization
import Hilbert16.RegularSubdivision.WSplit.ComparableCompactParameters
import Hilbert16.RegularSubdivision.WSplit.ComparableMeetingData
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalPolynomials
import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.RegularSubdivision.WSplit.NormalizedComparableDenominator
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.ScaledPoleGeometry
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.RegularSubdivision.WSplit.ZeroNumerator
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableCompactParameters
import Hilbert16.ScalarSubdivision.ComparableNormalizedRationalData
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedComparableDenominator
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact normalized rational data on actual comparable meeting bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The actual coefficient normalization gives a positive scale,
normalized numerator, uniformly bounded inverse poles and an exact
identity on every complex state. Source: 09-subdivision.tex:326–340. -/
theorem PreparedPoleBand_w.comparable_bin_normalized_rational
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (hδpos : 0 < δ) (hδ : δ < (2 * H)⁻¹ / 8)
    (v : Space (a + 1))
    (hv : v ∈ stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ)
    (hN : E.centeredComparableNumerator c.val r center v ≠ 0) :
    let N := E.centeredComparableNumerator c.val r center v
    let D := E.centeredComparableDenominator c.val r center v
    let M := max (max f.totalDegree g.totalDegree) (g.totalDegree + 1)
    let u := fun k => (E.scaledPole c.val r k v - (center : ℂ))⁻¹
    0 < rationalCoefficientScale M N D ∧
      (normalizedRationalNumerator M N D).natDegree ≤ M ∧
      polynomialCoefficientScale M (normalizedRationalNumerator M N D) = 1 ∧
      (∀ k, ‖u k‖ ≤ (((2 * H)⁻¹ / 2)⁻¹)) ∧
      ∀ z : ℂ, E.comparableBinExtension P c hH hpos r center δ (Fin.init v) (v (Fin.last a)) z =
        (rationalCoefficientScale M N D : ℂ) *
          ((normalizedRationalNumerator M N D).eval₂ Complex.ofRealHom z /
            (inversePolePolynomial u).eval z) := by
  have hnorm := E.comparable_bin_normalization P c hH hpos hsep r center δ hδpos hδ v hv hN
  have hdata := E.comparableMeetingBase_data P c hH hpos r center δ v hv
  have hDc := E.comparableMeetingBase_denominator_ne P c hH hpos hsep r center δ hδ v hv 0
    (Metric.mem_ball_self (by positivity))
  rw [Polynomial.eval₂_at_zero] at hDc
  change ((E.centeredComparableDenominator c.val r center v).coeff 0 : ℂ) ≠ 0 at hDc
  have hD : (E.centeredComparableDenominator c.val r center v).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact_mod_cast hDc
  have hpoly := E.normalizedComparableDenominator_inversePolePolynomial c.val r center v
    hdata.2.2.1 (ne_of_gt hdata.2.2.2.2.1) hD
  have hρ : 0 < (2 * H)⁻¹ := inv_pos.mpr (by positivity)
  have hu := E.comparable_inverse_poles_mem P c hH hpos hsep r center δ hδpos hδ v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  refine ⟨hnorm.1, (normalizedRationalNumerator_degree _ _ _).trans
    (E.centeredComparableNumerator_degree c.val r center v), hnorm.2.1,
    (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (half_pos hρ).le)).mp hu, fun z => ?_⟩
  have hden : (normalizedRationalDenominator (E.centeredComparableDenominator c.val r center v)).eval₂
      Complex.ofRealHom z =
        (inversePolePolynomial (fun k => (E.scaledPole c.val r k v - (center : ℂ))⁻¹)).eval z := by
    rw [← Polynomial.eval_map, hpoly]
  simpa only [complexRational, hden] using hnorm.2.2.2 z

#print axioms PreparedPoleBand_w.comparable_bin_normalized_rational

end Hilbert16.ScalarSubdivision
