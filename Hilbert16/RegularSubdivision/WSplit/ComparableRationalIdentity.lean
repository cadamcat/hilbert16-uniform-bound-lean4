import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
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
import Hilbert16.ScalarSubdivision.ComparableMeetingData
import Hilbert16.ScalarSubdivision.ComparableRationalIdentity
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedLeadingPrefactor
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Actual rational identities in centered comparable bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.comparableScaledPiece_scalar_rational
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
    (x : Space (a + 2)) (hx : x ∈ (E.comparableScaledPiece P c hH hpos r).region) :
    let S := E.comparableScaledPiece P c hH hpos r
    let v := clockBasePoint S x
    S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
      (E.comparableNumerator c.val r v).eval (S.coordinate x).2 /
        (E.comparableDenominator c.val r v).eval (S.coordinate x).2 := by
  let Q := E.preparation.prepared c.val
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  let S := E.comparableScaledPiece P c hH hpos r
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let t := (T.coordinate x).1
  let u := (P.coordinate x).2
  let s := E.radiusScale c.val r p t
  let γ : ℝ := Q.exponent (poleBandRadiusSlot_w f F j m r)
  let oldv := clockBasePoint P x
  let D := translatedPolynomial (fiberPolynomial_w g oldv)
    ((regularPoleBandCenters_w F j).center i.1 oldv) (stateSign i.2)
  let N := Polynomial.C (Q.side * t / (P.coordinate x).1) * poleBandNumerator_w f F j i oldv
  have hs : s ≠ 0 := ne_of_gt (E.comparable_scale_ratio P c hH hpos r x hx).1
  have hC := E.comparable_scale_coefficient_nonzero P c hH hpos r x hx
  have ht : 0 < t := T.positive_clock x hx.1
  have hmul : s * (u / s) = u := mul_div_cancel₀ u hs
  have hsc := E.comparableScaledPiece_scalar P c hH hpos r p ht hC (u / s)
  change S.scalar p (t, u / s) = T.scalar p (t, s * (u / s)) / s - γ * (u / s) at hsc
  rw [hmul] at hsc
  have hclock := preparedClockPiece_scalar_multiplier P (E.preparation.definableCell c.val)
    c.property Q x
  change T.scalar p (t, u) = Q.side * t / (P.coordinate x).1 * P.scalar p (P.coordinate x) at hclock
  rw [hclock, hscalar x hx.1.1] at hsc
  have hd : D.eval (s * (u / s)) ≠ 0 := by rw [hmul]; exact hden x hx.1.1
  have hres := rescaledRational_identity N D s γ (u / s) hs hd
  have hval : S.scalar p (t, u / s) =
      (rescaledNumerator N D s γ).eval (u / s) /
        (rescaledDenominator D s).eval (u / s) := by
    rw [← hres, hsc]
    simp only [N, Polynomial.eval_mul, Polynomial.eval_C, hmul]
    ring
  have hv : clockBasePoint S x = Fin.snoc p t := by
    rw [clockBasePoint_eq, E.comparableScaledPiece_coordinate]
  have hold := preparedClockPiece_original_base P (E.preparation.definableCell c.val) c.property Q x
  change PreparedFamily.originalClockPoint (E.preparation.prepared c.val) p t = oldv at hold
  dsimp only
  rw [hv, E.comparableScaledPiece_coordinate]
  simp only [PreparedPoleBand_w.comparableNumerator, PreparedPoleBand_w.comparableDenominator,
    Fin.init_snoc, Fin.snoc_last, hold]
  have holdclock : oldv (Fin.last a) = (P.coordinate x).1 := by
    change (clockBasePoint P x) (Fin.last a) = _
    rw [clockBasePoint_eq, Fin.snoc_last]
  rw [holdclock]
  exact hval

#print axioms PreparedPoleBand_w.comparableScaledPiece_scalar_rational

end Hilbert16.ScalarSubdivision
