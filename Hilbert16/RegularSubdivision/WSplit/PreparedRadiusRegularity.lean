import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusRegularity
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Regularity of pure radius scales on physical fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.radiusScale_definable (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) :
    GloballySubanalyticOn (preparedClockRegion P (E.preparation.cell c.val))
      (fun x => E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
        ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val)).coordinate x).1) := by
  let Q := E.preparation.prepared c.val
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  have hreg := T.region_definable
  have hc := globallySubanalyticOn_polynomial_preimage
    (Q.coefficientDefinable (poleBandRadiusSlot_w f F j m r))
      (fun k => MvPolynomial.X (Fin.castAdd 2 k))
  simp only [MvPolynomial.eval_X] at hc
  have hcoeff : GloballySubanalyticOn T.region
      (fun x => Q.coefficient (poleBandRadiusSlot_w f F j m r) (fun k => x (Fin.castAdd 2 k))) :=
    globallySubanalyticOn_mono hc hreg (fun x hx =>
      ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩)
  have hclock : GloballySubanalyticOn T.region (fun x => (T.coordinate x).1) := by
    simpa using T.coordinate_definable 0
  have hpow := globallySubanalyticOn_rpow_rat hclock
    (fun x hx => (T.positive_clock x hx).le) (Q.exponent (poleBandRadiusSlot_w f F j m r))
  exact globallySubanalyticOn_mul hcoeff hpow

theorem PreparedPoleBand_w.radiusScale_continuous (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (p : Space a) :
    ContinuousOn (fun z : Plane => E.radiusScale c.val r p
      ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate (Fin.append p (planeCoordinates z))).1)
      {z : Plane | Fin.append p (planeCoordinates z) ∈
        preparedClockRegion P (E.preparation.cell c.val)} := by
  let Q := E.preparation.prepared c.val
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  intro z hz
  have hclock := (T.coordinate_analytic p z hz).continuousAt.fst
  have hpow : ContinuousAt (fun w : Plane =>
      Real.rpow (T.coordinate (Fin.append p (planeCoordinates w))).1
        (Q.exponent (poleBandRadiusSlot_w f F j m r) : ℝ)) z := by
    simpa only [Real.rpow_eq_pow] using hclock.rpow_const
      (p := (Q.exponent (poleBandRadiusSlot_w f F j m r) : ℝ))
      (Or.inl (ne_of_gt (T.positive_clock _ hz)))
  exact (continuousAt_const.mul hpow).continuousWithinAt

theorem PreparedPoleBand_w.radiusScale_nonnegative (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    0 ≤ E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
      ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1 := by
  obtain ⟨K, hK, hb⟩ := E.radius_comparison P
  exact (mul_nonneg_iff_of_pos_left (lt_of_lt_of_le zero_lt_one hK)).mp
    ((radiusFamily_nonnegative _ _ r _).trans (hb c r x hx).2)

theorem PreparedPoleBand_w.radiusScale_positive (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hr : 0 < radiusFamily (poleBandDisplacement_w F j i) (poleBandCoefficients_w f F j i)
      r (clockBasePoint P x)) :
    0 < E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
      ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1 := by
  obtain ⟨K, hK, hb⟩ := E.radius_comparison P
  exact (mul_pos_iff_of_pos_left (lt_of_lt_of_le zero_lt_one hK)).mp
    (hr.trans_le (hb c r x hx).2)

#print axioms PreparedPoleBand_w.radiusScale_definable
#print axioms PreparedPoleBand_w.radiusScale_continuous
#print axioms PreparedPoleBand_w.radiusScale_positive

end Hilbert16.ScalarSubdivision
