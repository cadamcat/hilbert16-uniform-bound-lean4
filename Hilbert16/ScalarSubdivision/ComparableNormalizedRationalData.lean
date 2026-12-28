import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableAnalyticExtensions
import Hilbert16.ScalarSubdivision.ComparableCoefficientNormalization
import Hilbert16.ScalarSubdivision.ComparableCompactParameters
import Hilbert16.ScalarSubdivision.ComparableMeetingData
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.ComparableStateCharts
import Hilbert16.ScalarSubdivision.NormalizedComparableDenominator
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact normalized rational data on actual comparable meeting bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem comparable_inverse_pole_room {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ < ρ / 8) :
    2 * δ * (ρ / 2)⁻¹ ≤ 1 / 2 := by
  have heq : (ρ / 8) * (ρ / 2)⁻¹ = (1 / 4 : ℝ) := by
    field_simp [ne_of_gt hρ]
    <;> ring
  have h := mul_lt_mul_of_pos_right hδ (inv_pos.mpr (half_pos hρ))
  rw [heq] at h
  nlinarith

/-- The actual coefficient normalization gives a positive scale,
normalized numerator, uniformly bounded inverse poles and an exact
identity on every complex state. Source: 09-subdivision.tex:326–340. -/
theorem PreparedPoleBand.comparable_bin_normalized_rational
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖)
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

#print axioms comparable_inverse_pole_room
#print axioms PreparedPoleBand.comparable_bin_normalized_rational

end Hilbert16.ScalarSubdivision
