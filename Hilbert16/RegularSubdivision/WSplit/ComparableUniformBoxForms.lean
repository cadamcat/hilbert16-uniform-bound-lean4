import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticActual
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticExtensions
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientDefinability
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientNormalization
import Hilbert16.RegularSubdivision.WSplit.ComparableCompactParameters
import Hilbert16.RegularSubdivision.WSplit.ComparableMeetingData
import Hilbert16.RegularSubdivision.WSplit.ComparableNormalizedRationalData
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalIdentity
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
import Hilbert16.ScalarSubdivision.CenteredRationalBins
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableAnalyticActual
import Hilbert16.ScalarSubdivision.ComparableCoefficientDefinability
import Hilbert16.ScalarSubdivision.ComparableNormalizedRationalData
import Hilbert16.ScalarSubdivision.ComparableUniformBoxForms
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RationalUniformBoxForms
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Uniform boxes on nonzero comparable scalar restrictions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- Every nonzero comparable restriction carries actual uniform box data,
including the full clock correction in its rational numerator.
Source: 09-subdivision.tex:271–289,313–340. -/
theorem PreparedPoleBand_w.comparable_uniformBoxForm
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement_w F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2)
    (center δ : ℝ) (hδpos : 0 < δ) (hδ : δ < (2 * H)⁻¹ / 8)
    (Q : ScalarIdentityPiece A)
    (hsub : Q.region ⊆ (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ).region)
    (hcoord : Q.coordinate = (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ).coordinate)
    (hscalar : Q.scalar = (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ).scalar)
    (hN : ∀ x ∈ Q.region, E.centeredComparableNumerator c.val r center (clockBasePoint Q x) ≠ 0) :
    ∃ B : UniformBoxForm Q, B.Certified := by
  let M := max (max f.totalDegree g.totalDegree) (g.totalDegree + 1)
  let rawN := E.centeredComparableNumerator c.val r center
  let rawD := E.centeredComparableDenominator c.val r center
  let S := E.comparableScaledPiece P c hH hpos r
  let bin := centeredStateBinPiece S center δ
  let V := stateBinMeetingBase S center δ
  let L (p : Space a) (τ : ℝ) := rationalCoefficientScale M (rawN (Fin.snoc p τ)) (rawD (Fin.snoc p τ))
  let N (p : Space a) (τ : ℝ) := normalizedRationalNumerator M (rawN (Fin.snoc p τ)) (rawD (Fin.snoc p τ))
  let u (p : Space a) (τ : ℝ) := fun k => (E.scaledPole c.val r k (Fin.snoc p τ) - (center : ℂ))⁻¹
  have hρ : 0 < (2 * H)⁻¹ := inv_pos.mpr (by positivity)
  have hbase : ∀ x ∈ Q.region, clockBasePoint Q x ∈ V := by
    intro x hx
    have heq : clockBasePoint Q x = clockBasePoint bin x := by
      rw [clockBasePoint_eq, clockBasePoint_eq, hcoord]
    rw [heq, centeredStateBinPiece_clockBasePoint]
    exact ⟨x, hsub hx, rfl⟩
  have hstate : ∀ x ∈ Q.region, |(Q.coordinate x).2| < δ := by
    intro x hx
    rw [hcoord]
    exact centeredStateBinPiece_state_small S center δ (hsub hx)
  obtain ⟨B, horder, hradius⟩ : ∃ B : UniformBoxForm Q, B.order = M ∧ B.radius = δ := by
    apply uniformBoxForm_of_normalized_rational hformula hupper Q M (F.degree j.val)
      (inv_nonneg.mpr (half_pos hρ).le) hδpos (comparable_inverse_pole_room hρ hδ)
      L N u (E.comparableBinExtension P c hH hpos r center δ)
      (E.comparableBinExtension_analytic P c hH hpos hsep r center δ hδ)
    · intro x hx
      rw [hcoord, hscalar]
      exact E.comparableBinExtension_actual_of_rational P c hH hpos r hrat center δ x (hsub hx)
    · intro x hx
      have hnorm := E.comparable_bin_normalized_rational P c hH hpos hsep r center δ hδpos hδ
        (clockBasePoint Q x) (hbase x hx) (hN x hx)
      simp only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last] at hnorm
      obtain ⟨hL, hdeg, hscale, hu, heq⟩ := hnorm
      exact ⟨hL, hdeg, hscale, hu, hstate x hx, heq⟩
  have hregular : ∀ v ∈ V, ∀ z ∈ Metric.ball (0 : ℂ) (2 * δ),
      (rawD v).eval₂ Complex.ofRealHom z ≠ 0 :=
    E.comparableMeetingBase_denominator_ne P c hH hpos hsep r center δ hδ
  have hcoeff := E.comparableMeetingBase_polynomials_definable P c hH hpos r center δ
  refine ⟨B, M, g.totalDegree, rawN, rawD, V, horder.le,
    E.centeredComparableNumerator_degree c.val r center,
    E.centeredComparableDenominator_degree c.val r center, ?_, ?_,
    stateBinMeetingBase_definable S center δ, ?_, ?_, hcoeff.1, hcoeff.2⟩
  · intro x hx
    dsimp only
    intro hz
    rw [← clockBasePoint_eq Q x] at hz
    have harg : ((Q.coordinate x).2 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * δ) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [hstate x hx]
    have h := hregular _ (hbase x hx) _ harg
    change (rawD (clockBasePoint Q x)).eval₂
      Complex.ofRealHom (Complex.ofRealHom (Q.coordinate x).2) ≠ 0 at h
    rw [Polynomial.eval₂_at_apply] at h
    exact h (by rw [hz, map_zero])
  · intro x hx
    dsimp only
    have hclock : Fin.snoc (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 = clockBasePoint bin x := by
      rw [← clockBasePoint_eq Q x, clockBasePoint_eq, clockBasePoint_eq, hcoord]
    rw [hclock, hcoord, hscalar]
    exact centeredStateBinPiece_rational_at S (E.comparableNumerator c.val r)
      (E.comparableDenominator c.val r) hrat center δ x (hsub hx)
  · intro x hx
    rw [← clockBasePoint_eq Q x]
    exact hbase x hx
  · intro v hv z hz
    rw [hradius] at hz
    exact hregular v hv z hz

#print axioms PreparedPoleBand_w.comparable_uniformBoxForm

end Hilbert16.ScalarSubdivision
