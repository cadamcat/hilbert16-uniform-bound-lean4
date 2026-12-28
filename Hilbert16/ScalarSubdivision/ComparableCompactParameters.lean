import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableAnalyticExtensions
import Hilbert16.ScalarSubdivision.ComparableCoefficientNormalization
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.ComparableStateCharts
import Hilbert16.ScalarSubdivision.NormalizedCoefficientCompactness
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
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
/-! # Actual comparable data in fixed compact normalized parameter sets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.comparable_inverse_poles_mem
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (hδpos : 0 < δ) (hδ : δ < (2 * H)⁻¹ / 8)
    (v : Space (a + 1))
    (hv : v ∈ stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ) :
    (fun k => (E.scaledPole c.val r k v - (center : ℂ))⁻¹) ∈
      Metric.closedBall (0 : Fin (F.degree j.val) → ℂ) (((2 * H)⁻¹ / 2)⁻¹) := by
  have hρ : 0 < (2 * H)⁻¹ := inv_pos.mpr (by positivity)
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (half_pos hρ).le)).mpr
  intro k
  have hbound := stateBinMeetingBase_pole_free
    (E.comparableScaledPiece P c hH hpos r) (E.scaledPole c.val r) hρ hδ
    (fun x hx k => E.comparableScaledPiece_pole_distance P c hH hpos hsep r x hx k)
    center hv k (z := (center : ℂ)) (by simp only [sub_self, norm_zero]; positivity)
  rw [norm_sub_rev] at hbound
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (half_pos hρ) hbound.le

/-- The exact normalized coefficients and inverse pole locations of
every admitted nonzero field, together with every smaller real state,
belong to one fixed compact set. Source: 09-subdivision.tex:326–340. -/
theorem PreparedPoleBand.comparable_normalized_parameters_mem
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (hδpos : 0 < δ) (hδ : δ < (2 * H)⁻¹ / 8)
    (v : Space (a + 1))
    (hv : v ∈ stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ)
    (hN : E.centeredComparableNumerator c.val r center v ≠ 0)
    (z : ℝ) (hz : |z| ≤ δ) :
    let N := E.centeredComparableNumerator c.val r center v
    let D := E.centeredComparableDenominator c.val r center v
    let M := max (max f.totalDegree g.totalDegree) (g.totalDegree + 1)
    (((fun k : Fin (M + 1) => (normalizedRationalNumerator M N D).coeff k.val),
      (fun k => (E.scaledPole c.val r k v - (center : ℂ))⁻¹)), z) ∈
        ((normalizedCoefficientSet M ×ˢ
          Metric.closedBall (0 : Fin (F.degree j.val) → ℂ) (((2 * H)⁻¹ / 2)⁻¹)) ×ˢ Icc (-δ) δ) := by
  have hnorm := E.comparable_bin_normalization P c hH hpos hsep r center δ hδpos hδ v hv hN
  exact ⟨⟨hnorm.2.1,
    E.comparable_inverse_poles_mem P c hH hpos hsep r center δ hδpos hδ v hv⟩, abs_le.mp hz⟩

#print axioms PreparedPoleBand.comparable_inverse_poles_mem
#print axioms PreparedPoleBand.comparable_normalized_parameters_mem

end Hilbert16.ScalarSubdivision
