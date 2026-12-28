import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Regularity of pure radius scales on physical fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.radiusScale_definable (E : PreparedPoleBand f F j i earlier)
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
    (Q.coefficientDefinable (poleBandRadiusSlot f F j m r))
      (fun k => MvPolynomial.X (Fin.castAdd 2 k))
  simp only [MvPolynomial.eval_X] at hc
  have hcoeff : GloballySubanalyticOn T.region
      (fun x => Q.coefficient (poleBandRadiusSlot f F j m r) (fun k => x (Fin.castAdd 2 k))) :=
    globallySubanalyticOn_mono hc hreg (fun x hx =>
      ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩)
  have hclock : GloballySubanalyticOn T.region (fun x => (T.coordinate x).1) := by
    simpa using T.coordinate_definable 0
  have hpow := globallySubanalyticOn_rpow_rat hclock
    (fun x hx => (T.positive_clock x hx).le) (Q.exponent (poleBandRadiusSlot f F j m r))
  exact globallySubanalyticOn_mul hcoeff hpow

theorem PreparedPoleBand.radiusScale_continuous (E : PreparedPoleBand f F j i earlier)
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
        (Q.exponent (poleBandRadiusSlot f F j m r) : ℝ)) z := by
    simpa only [Real.rpow_eq_pow] using hclock.rpow_const
      (p := (Q.exponent (poleBandRadiusSlot f F j m r) : ℝ))
      (Or.inl (ne_of_gt (T.positive_clock _ hz)))
  exact (continuousAt_const.mul hpow).continuousWithinAt

theorem PreparedPoleBand.radiusScale_nonnegative (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    0 ≤ E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
      ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1 := by
  obtain ⟨K, hK, hb⟩ := E.radius_comparison P
  exact (mul_nonneg_iff_of_pos_left (lt_of_lt_of_le zero_lt_one hK)).mp
    ((radiusFamily_nonnegative _ _ r _).trans (hb c r x hx).2)

theorem PreparedPoleBand.radiusScale_positive (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hr : 0 < radiusFamily (poleBandDisplacement F j i) (poleBandCoefficients f F j i)
      r (clockBasePoint P x)) :
    0 < E.radiusScale c.val r (fun k => x (Fin.castAdd 2 k))
      ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
        (E.preparation.prepared c.val)).coordinate x).1 := by
  obtain ⟨K, hK, hb⟩ := E.radius_comparison P
  exact (mul_pos_iff_of_pos_left (lt_of_lt_of_le zero_lt_one hK)).mp
    (hr.trans_le (hb c r x hx).2)

#print axioms PreparedPoleBand.radiusScale_definable
#print axioms PreparedPoleBand.radiusScale_continuous
#print axioms PreparedPoleBand.radiusScale_positive

end Hilbert16.ScalarSubdivision
