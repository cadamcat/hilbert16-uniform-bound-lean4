import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticExtensions
import Hilbert16.RegularSubdivision.WSplit.ComparableMeetingData
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalIdentity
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
import Hilbert16.ScalarSubdivision.CenteredRationalBins
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableAnalyticActual
import Hilbert16.ScalarSubdivision.ComparableAnalyticExtensions
import Hilbert16.ScalarSubdivision.ComparableRationalIdentity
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
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Analytic extensions equal the actual comparable-bin fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.comparableBinExtension_actual_of_rational
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2)
    (center δ : ℝ) (x : Space (a + 2))
    (hx : x ∈ (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ).region) :
    let B := centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ
    E.comparableBinExtension P c hH hpos r center δ (fun l => x (Fin.castAdd 2 l))
      (B.coordinate x).1 ((B.coordinate x).2 : ℂ) =
        (B.scalar (fun l => x (Fin.castAdd 2 l)) (B.coordinate x) : ℂ) := by
  let S := E.comparableScaledPiece P c hH hpos r
  let B := centeredStateBinPiece S center δ
  have hmeeting : clockBasePoint S x ∈ stateBinMeetingBase S center δ := ⟨x, hx, rfl⟩
  have hb : Fin.snoc (fun l => x (Fin.castAdd 2 l)) (B.coordinate x).1 = clockBasePoint S x := by
    rw [← clockBasePoint_eq B x, centeredStateBinPiece_clockBasePoint]
  change admittedRationalExtension (stateBinMeetingBase S center δ)
    (E.centeredComparableNumerator c.val r center)
    (E.centeredComparableDenominator c.val r center)
    (Fin.snoc (fun l => x (Fin.castAdd 2 l)) (B.coordinate x).1) ((B.coordinate x).2 : ℂ) = _
  rw [hb, admittedRationalExtension_eq _ _ _ hmeeting, complexRational_real]
  have h := centeredStateBinPiece_rational_at S (E.comparableNumerator c.val r)
    (E.comparableDenominator c.val r) hrat center δ x hx
  dsimp only at h
  rw [centeredStateBinPiece_clockBasePoint] at h
  exact congrArg (fun y : ℝ => (y : ℂ)) h.symm

/-- The larger-disk extension agrees with the physical scalar chart.
Both the original clock multiplier and the scale derivative correction
are included in its numerator. Source: 09-subdivision.tex:271–289. -/
theorem PreparedPoleBand_w.comparableBinExtension_actual
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
            ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (hden : ∀ x ∈ P.region,
      (translatedPolynomial (fiberPolynomial_w g (clockBasePoint P x))
        ((regularPoleBandCenters_w F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
          (P.coordinate x).2 ≠ 0)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center δ : ℝ) (x : Space (a + 2))
    (hx : x ∈ (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ).region) :
    let B := centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ
    E.comparableBinExtension P c hH hpos r center δ (fun l => x (Fin.castAdd 2 l))
      (B.coordinate x).1 ((B.coordinate x).2 : ℂ) =
        (B.scalar (fun l => x (Fin.castAdd 2 l)) (B.coordinate x) : ℂ) :=
  E.comparableBinExtension_actual_of_rational P c hH hpos r
    (E.comparableScaledPiece_scalar_rational P hscalar hden c hH hpos r) center δ x hx

#print axioms PreparedPoleBand_w.comparableBinExtension_actual

end Hilbert16.ScalarSubdivision
