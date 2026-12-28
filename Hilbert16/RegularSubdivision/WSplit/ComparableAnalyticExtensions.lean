import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ComparableMeetingData
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalPolynomials
import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.ScaledPoleGeometry
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableAnalyticExtensions
import Hilbert16.ScalarSubdivision.ComparableMeetingData
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Rational analytic extensions on actual comparable-bin bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.comparableMeetingBase_denominator_ne
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (hδ : δ < (2 * H)⁻¹ / 8) (v : Space (a + 1))
    (hv : v ∈ stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ)
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) (2 * δ)) :
    (E.centeredComparableDenominator c.val r center v).eval₂ Complex.ofRealHom z ≠ 0 := by
  have hdata := E.comparableMeetingBase_data P c hH hpos r center δ v hv
  apply E.centeredComparableDenominator_ne c.val r center v hdata.2.2.1
    (ne_of_gt hdata.2.2.2.2.1) z
  intro k heq
  have hρ : 0 < (2 * H)⁻¹ := inv_pos.mpr (by positivity)
  have hz' : ‖(z + (center : ℂ)) - (center : ℂ)‖ < 2 * δ := by
    simpa only [add_sub_cancel_right, Metric.mem_ball, dist_zero_right] using hz
  have hbound := stateBinMeetingBase_pole_free
    (E.comparableScaledPiece P c hH hpos r) (E.scaledPole c.val r) hρ hδ
    (fun x hx k => E.comparableScaledPiece_pole_distance P c hH hpos hsep r x hx k)
    center hv k hz'
  have heq' : z + (center : ℂ) = E.scaledPole c.val r k v := by rw [heq]; ring
  rw [heq', sub_self, norm_zero] at hbound
  exact (not_lt_of_ge (le_of_lt (half_pos hρ))) hbound

/-- The larger-disk extension is rational on the actual meeting base and
zero elsewhere, so it is analytic in the state at every parameter and
clock value. Source: 09-subdivision.tex:278–289. -/
def PreparedPoleBand_w.comparableBinExtension
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (p : Space a) (t : ℝ) (z : ℂ) : ℂ :=
  admittedRationalExtension
    (stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ)
    (E.centeredComparableNumerator c.val r center)
    (E.centeredComparableDenominator c.val r center) (Fin.snoc p t) z

theorem PreparedPoleBand_w.comparableBinExtension_analytic
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (hδ : δ < (2 * H)⁻¹ / 8) (p : Space a) (t : ℝ) :
    AnalyticOnNhd ℂ (E.comparableBinExtension P c hH hpos r center δ p t)
      (Metric.ball 0 (2 * δ)) :=
  admittedRationalExtension_analytic _ _ _ _
    (E.comparableMeetingBase_denominator_ne P c hH hpos hsep r center δ hδ) (Fin.snoc p t)

#print axioms PreparedPoleBand_w.comparableMeetingBase_denominator_ne
#print axioms PreparedPoleBand_w.comparableBinExtension_analytic

end Hilbert16.ScalarSubdivision
