import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableAnalyticExtensions
import Hilbert16.ScalarSubdivision.ComparableCoefficientDefinability
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.ComparableStateCharts
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Definable positive normalization of actual comparable-bin fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.comparable_normalization_definable
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (center δ : ℝ) :
    let B := stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ
    let N := E.centeredComparableNumerator c.val r center
    let D := E.centeredComparableDenominator c.val r center
    let M := max (max f.totalDegree g.totalDegree) (g.totalDegree + 1)
    GloballySubanalyticOn B (fun v => rationalCoefficientScale M (N v) (D v)) ∧
      DefinablePolynomialFamily B (fun v => normalizedRationalNumerator M (N v) (D v)) ∧
      DefinablePolynomialFamily B (fun v => normalizedRationalDenominator (D v)) := by
  have hB := stateBinMeetingBase_definable (E.comparableScaledPiece P c hH hpos r) center δ
  obtain ⟨hN, hD⟩ := E.comparableMeetingBase_polynomials_definable P c hH hpos r center δ
  exact ⟨rationalCoefficientScale_definable hB hN hD _,
    normalizedRationalNumerator_definable hB hN hD _,
    centerNormalizedPolynomial_definable hB hD hD⟩

/-- Every nonzero new numerator has a positive definable scale and an
exact normalized rational representation. The denominator equals one at
the center and the numerator coefficient sum equals one.
Source: 09-subdivision.tex:326–340. -/
theorem PreparedPoleBand.comparable_bin_normalization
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
    0 < rationalCoefficientScale M N D ∧
      polynomialCoefficientScale M (normalizedRationalNumerator M N D) = 1 ∧
      (normalizedRationalDenominator D).eval 0 = 1 ∧
      ∀ z : ℂ, E.comparableBinExtension P c hH hpos r center δ (Fin.init v) (v (Fin.last a)) z =
        (rationalCoefficientScale M N D : ℂ) *
          complexRational (normalizedRationalNumerator M N D) (normalizedRationalDenominator D) z := by
  let N := E.centeredComparableNumerator c.val r center v
  let D := E.centeredComparableDenominator c.val r center v
  have hDc := E.comparableMeetingBase_denominator_ne P c hH hpos hsep r center δ hδ v hv 0
    (Metric.mem_ball_self (by positivity))
  rw [Polynomial.eval₂_at_zero] at hDc
  have hD : D.eval 0 ≠ 0 := by
    change (D.coeff 0 : ℂ) ≠ 0 at hDc
    have hcoeff : D.coeff 0 ≠ 0 := by exact_mod_cast hDc
    simpa only [← Polynomial.coeff_zero_eq_eval_zero] using hcoeff
  have hdegree := E.centeredComparableNumerator_degree c.val r center v
  refine ⟨rationalCoefficientScale_positive N D hdegree hN hD,
    normalizedRationalNumerator_scale N D hdegree hN hD,
    normalizedRationalDenominator_center D hD, fun z => ?_⟩
  change admittedRationalExtension
    (stateBinMeetingBase (E.comparableScaledPiece P c hH hpos r) center δ)
    (E.centeredComparableNumerator c.val r center)
    (E.centeredComparableDenominator c.val r center)
    (Fin.snoc (Fin.init v) (v (Fin.last a))) z = _
  rw [Fin.snoc_init_self, admittedRationalExtension_eq _ _ _ hv]
  exact rationalCoefficientNormalization_identity N D hdegree hN hD z

#print axioms PreparedPoleBand.comparable_normalization_definable
#print axioms PreparedPoleBand.comparable_bin_normalization

end Hilbert16.ScalarSubdivision
