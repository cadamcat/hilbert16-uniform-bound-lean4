import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.InverseActionDeriv
import Hilbert16.AdditiveA.Pending.PassageSectorWide
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyRegular
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeTerm
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.DriftPositiveBalancedCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Independence of the charge coefficients of the dummy flow from the charge budget -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom chargeArguments chargePower
  chargeFringeSum chargeFringeTerm chargeSeries chargeProfileSum chargeBoundedTerm inverseAction)
open scoped BigOperators

private def roomSlowPathFactor (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.slow.count, Real.rpow 3 |((D.slow.exponent j : ℚ) : ℝ)|

/-- Slow profile anchor-scaling factor at `R_lat = 16 R ≤ 128 ‖Q‖`. -/
private def roomSlowAnchorFactor (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.slow.count, Real.rpow 128 |((D.slow.exponent j : ℚ) : ℝ)|

/-- Right fast profile factor at the outer endpoint (`1/2 ≤ ‖p/Q‖ ≤ 2`). -/
private def roomOuterRightFactor (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.right.count, Real.rpow 2 |((D.rightPower j : ℚ) : ℝ)|

/-- Fast profile sup and speed-integral factor along the action path of margin `passageMargin D`.
Source: `06-additive.tex:137–155`. -/
private def roomFastPathFactor (D : AdditiveBRoomData) : ℝ :=
  1 + 36 * (1 + passageMargin D) +
    (∑ j : Fin D.left.count,
      36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower j : ℚ) : ℝ)|) *
        ((Nat.ceil |((D.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ)) +
    (∑ j : Fin D.right.count,
      36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower j : ℚ) : ℝ)|) *
        ((Nat.ceil |((D.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ))

private lemma roomFactors_pos (D : AdditiveBRoomData) :
    1 ≤ roomSlowPathFactor D ∧ 1 ≤ roomSlowAnchorFactor D ∧
      1 ≤ roomOuterRightFactor D ∧ 1 ≤ roomFastPathFactor D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold roomSlowPathFactor
    have h : 0 ≤ ∑ j : Fin D.slow.count, Real.rpow 3 |((D.slow.exponent j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomSlowAnchorFactor
    have h : 0 ≤ ∑ j : Fin D.slow.count, Real.rpow 128 |((D.slow.exponent j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomOuterRightFactor
    have h : 0 ≤ ∑ j : Fin D.right.count, Real.rpow 2 |((D.rightPower j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomFastPathFactor
    have hM : 0 ≤ passageMargin D := by
      unfold passageMargin
      have h1 : 0 ≤ ∑ j, |((D.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ ∑ j, |((D.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hL : 0 ≤ ∑ j : Fin D.left.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hR : 0 ≤ ∑ j : Fin D.right.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith

private lemma additiveBChargeRoomFraction_explicit (D : AdditiveBRoomData) :
    additiveBChargeRoomFraction D =
      min (1 / 4096)
        (1 / (2048 *
          (roomSlowPathFactor D + roomSlowAnchorFactor D + roomOuterRightFactor D +
            roomFastPathFactor D) *
          (1 + max 0 D.boundRatio))) :=
  rfl

private lemma additiveBChargeRoomFraction_le_inv4096 (D : AdditiveBRoomData) :
    additiveBChargeRoomFraction D ≤ 1 / 4096 := by
  rw [additiveBChargeRoomFraction_explicit]
  exact min_le_left _ _

private lemma commonRadii_inside_transformation_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) :
    64 * P.profileRadius < T.profileRadius ∧
    64 * P.ordinaryRadius < T.parameterRadius ∧
    64 * P.ordinaryRadius < T.stateRadius ∧
    2 * A.formal.fastRadius < T.fastRadius := by
  have hp1 := P.profile_inside
  have hp2 := A.formal.profileRoom
  have ho1 := P.ordinary_inside
  have ho2 := (lt_min_iff.mp A.formal.ordinaryRoom).1
  have ho3 := (lt_min_iff.mp A.formal.ordinaryRoom).2
  exact ⟨by linarith, by linarith, by linarith, A.formal.fastRoom⟩

private lemma innerClock_mem_innerRoom_local (G : AdditiveLateralGeometry) (upper : Bool)
    {θ₀ α₀ R : ℝ} {q : ℂ} (hθG : G.threshold < θ₀) (hθ3 : 3 ≤ θ₀)
    (hα_tilt : α₀ ≤ G.tilt / 64) (hα_small : α₀ ≤ 1 / 512)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hqR : ‖q‖ < 4 * R) :
    G.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧ q ∈ G.innerRoom upper ‖q‖ (16 * R) ∧
      G.logarithm upper ‖q‖ (16 * R) q = Complex.log q := by
  rcases hq with ⟨hq_re_θ, hq_side⟩
  have hq_re_pos : 0 < q.re := by linarith
  have hq_re_le : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hq_norm_3 : 3 < ‖q‖ := by linarith
  have hq_thresh : G.threshold < ‖q‖ := by linarith
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  have h16R_pos : 0 < 16 * R := by linarith
  let u : ℝ := if upper then q.im else -q.im
  have hu_side : -(α₀ * q.re) < u := hq_side
  have hnorm_le_sum : ‖q‖ ≤ q.re + |u| := by
    have hsq : ‖q‖ ^ 2 ≤ (q.re + |u|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him_sq : q.im * q.im = |u| ^ 2 := by
        cases upper <;> simp [u, sq_abs] <;> ring
      have hpos_prod : 0 ≤ 2 * q.re * |u| := by positivity
      linarith
    exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).mp hsq
  have hobs : G.obstacle * ‖q‖ - G.tilt * |q.re| < (if upper then q.im else -q.im) := by
    rw [abs_of_pos hq_re_pos]
    change G.obstacle * ‖q‖ - G.tilt * q.re < u
    have hobs_lt : G.obstacle * ‖q‖ < (G.tilt / 4) * ‖q‖ :=
      mul_lt_mul_of_pos_right G.obstacle_small (by positivity)
    have ht_pos : 0 < G.tilt := G.tilt_positive
    have ht_sm : G.tilt < 1 / 8 := G.tilt_small
    by_cases hu0 : 0 ≤ u
    · have hnorm_u : ‖q‖ ≤ q.re + u := by rwa [abs_of_nonneg hu0] at hnorm_le_sum
      nlinarith
    · replace hu0 : u < 0 := lt_of_not_ge hu0
      have habs_u : |u| = -u := abs_of_neg hu0
      have hu_bound : -u < (1 / 512) * q.re := by nlinarith
      have hq_lt_2re : ‖q‖ < 2 * q.re := by linarith
      nlinarith
  have hpoly : q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper :=
    Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large
      h16R_pos (by linarith) hobs
  have hinner : q ∈ G.innerRoom upper ‖q‖ (16 * R) :=
    ⟨hpoly, by linarith, by linarith⟩
  have hlog : G.logarithm upper ‖q‖ (16 * R) q = Complex.log q :=
    Hilbert16.AdditiveA.lateral_logarithm_eq_log G upper hq_thresh h4qR hpoly (Or.inl hq_re_pos)
  exact ⟨hq_thresh, h4qR, hinner, hlog⟩

private lemma norm_exp_rat_mul_log_sub_le_local {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    {B : ℝ} (hB1 : 1 ≤ B) (h12 : ‖z₁‖ ≤ B * ‖z₂‖) (h21 : ‖z₂‖ ≤ B * ‖z₁‖) (r : ℚ) :
    ‖Complex.exp (((r : ℚ) : ℂ) * (Complex.log z₁ - Complex.log z₂))‖ ≤
      B ^ (Nat.ceil |(r : ℝ)|) := by
  have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hz₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  rw [Complex.norm_exp]
  have hre : (((r : ℚ) : ℂ) * (Complex.log z₁ - Complex.log z₂)).re =
      (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) := by
    simp [Complex.mul_re, Complex.sub_re, Complex.log_re]
  rw [hre]
  have hlog1 : Real.log ‖z₁‖ - Real.log ‖z₂‖ ≤ Real.log B := by
    have h := Real.log_le_log hz₁_pos h12
    rw [Real.log_mul hB_pos.ne' hz₂_pos.ne'] at h
    linarith
  have hlog2 : Real.log ‖z₂‖ - Real.log ‖z₁‖ ≤ Real.log B := by
    have h := Real.log_le_log hz₂_pos h21
    rw [Real.log_mul hB_pos.ne' hz₁_pos.ne'] at h
    linarith
  have habs_log : |Real.log ‖z₁‖ - Real.log ‖z₂‖| ≤ Real.log B :=
    abs_le.mpr ⟨by linarith, hlog1⟩
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hprod_le : (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) ≤
      Real.log (B ^ (Nat.ceil |(r : ℝ)|)) := by
    calc (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖)
        ≤ |(r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖)| := le_abs_self _
      _ = |(r : ℝ)| * |Real.log ‖z₁‖ - Real.log ‖z₂‖| := abs_mul _ _
      _ ≤ (Nat.ceil |(r : ℝ)| : ℝ) * Real.log B :=
          mul_le_mul (Nat.le_ceil |(r : ℝ)|) habs_log (abs_nonneg _) (by positivity)
      _ = Real.log (B ^ (Nat.ceil |(r : ℝ)|)) := (Real.log_pow B _).symm
  exact (Real.exp_le_exp.mpr hprod_le).trans_eq (Real.exp_log (pow_pos hB_pos _))

private lemma smoothStep_Icc_and_deriv_local :
    smoothStep 0 = 0 ∧ smoothStep 1 = 1 ∧ smoothStepDeriv 0 = 0 ∧ smoothStepDeriv 1 = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, smoothStep x ∈ Icc (0 : ℝ) 1 ∧ |smoothStepDeriv x| ≤ 3 / 2) ∧
    (∀ x : ℝ, HasDerivAt smoothStep (smoothStepDeriv x) x) := by
  refine ⟨by unfold smoothStep; ring, by unfold smoothStep; ring,
    by unfold smoothStepDeriv; ring, by unfold smoothStepDeriv; ring, ?_, ?_⟩
  · intro x ⟨hx0, hx1⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold smoothStep
      calc 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
        _ = 3 * x ^ 2 - 2 * x ^ 3 := by ring
    · unfold smoothStep
      have h : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    · unfold smoothStepDeriv
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (2 * x - 1)]
  · intro x
    unfold smoothStep smoothStepDeriv
    have hd2 : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (3 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul 3
    have hd3 : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (2 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 2
    exact (hd2.sub hd3).congr_deriv (by ring)

private lemma hasDerivWithinAt_Icc_glue_local {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f f' : ℝ → ℂ}
    (hdA : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hdB : ∀ t ∈ Icc b c, HasDerivWithinAt f (f' t) (Icc b c) t) :
    ∀ t ∈ Icc a c, HasDerivWithinAt f (f' t) (Icc a c) t := by
  intro t ht
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases htb : t ≤ b
    · exact hdA t ⟨ht.1, htb⟩
    · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε _
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge htb)),
        self_mem_nhdsWithin] with s hs1 hs2
      exfalso
      linarith [hs2.2, Set.mem_Ioi.mp hs1]
  · by_cases hbt : b ≤ t
    · exact hdB t ⟨hbt, ht.2⟩
    · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε _
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hbt)),
        self_mem_nhdsWithin] with s hs1 hs2
      exfalso
      linarith [hs2.1, Set.mem_Iio.mp hs1]

private lemma continuousOn_Icc_glue_local {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f : ℝ → ℂ} (hcA : ContinuousOn f (Icc a b)) (hcB : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) := by
  intro t ht
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases htb : t ≤ b
    · exact hcA t ⟨ht.1, htb⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε _
      refine ⟨t - b, by linarith, fun s hs hdist => ?_⟩
      exfalso
      rw [Real.dist_eq] at hdist
      linarith [hs.2, (abs_lt.mp hdist).1]
  · by_cases hbt : b ≤ t
    · exact hcB t ⟨hbt, ht.2⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε _
      refine ⟨b - t, by linarith, fun s hs hdist => ?_⟩
      exfalso
      rw [Real.dist_eq] at hdist
      linarith [hs.1, (abs_lt.mp hdist).2]

set_option maxHeartbeats 1600000 in
private lemma cone_segment_bounds_local {κ R_low R_high : ℝ} {upper : Bool} {x y : ℂ} {t : ℝ}
    (hκ0 : 0 ≤ κ) (hκ_sm : κ ≤ 1 / 512) (hR_low : 0 ≤ R_low)
    (hx_re : 0 < x.re) (hy_re : 0 < y.re)
    (hx_cone : -(κ * x.re) < Hilbert16.AdditiveA.sideIm upper x)
    (hy_cone : -(κ * y.re) < Hilbert16.AdditiveA.sideIm upper y)
    (hx_lo : 63 / 64 * R_low ≤ ‖x‖) (hy_lo : 63 / 64 * R_low ≤ ‖y‖)
    (hx_hi : ‖x‖ ≤ R_high) (hy_hi : ‖y‖ ≤ R_high)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := x + (t : ℂ) * (y - x)
    0 < z.re ∧ -(κ * z.re) < Hilbert16.AdditiveA.sideIm upper z ∧
      3 / 5 * R_low ≤ ‖z‖ ∧ ‖z‖ ≤ R_high ∧
      -(κ * ‖x‖ * ‖y‖) < (x * starRingEnd ℂ y).re := by
  let a := 1 - t
  let b := t
  have ha : 0 ≤ a := by dsimp [a]; linarith [ht.2]
  have hb : 0 ≤ b := ht.1
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hz_eq : x + (t : ℂ) * (y - x) = (a : ℂ) * x + (b : ℂ) * y := by
    dsimp [a, b]; push_cast; ring
  let sx := Hilbert16.AdditiveA.sideIm upper x
  let sy := Hilbert16.AdditiveA.sideIm upper y
  have hdot_eq : (x * starRingEnd ℂ y).re = x.re * y.re + sx * sy := by
    cases upper <;>
      simp [sx, sy, Hilbert16.AdditiveA.sideIm, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
  have hsx_lo : -(κ * ‖x‖) < sx :=
    lt_of_le_of_lt (neg_le_neg (mul_le_mul_of_nonneg_left (Complex.re_le_norm x) hκ0)) hx_cone
  have hsy_lo : -(κ * ‖y‖) < sy :=
    lt_of_le_of_lt (neg_le_neg (mul_le_mul_of_nonneg_left (Complex.re_le_norm y) hκ0)) hy_cone
  have hsx_hi : sx ≤ ‖x‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm x)
    cases upper <;> dsimp [sx, Hilbert16.AdditiveA.sideIm] <;> linarith
  have hsy_hi : sy ≤ ‖y‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm y)
    cases upper <;> dsimp [sy, Hilbert16.AdditiveA.sideIm] <;> linarith
  have hdot : -(κ * ‖x‖ * ‖y‖) < (x * starRingEnd ℂ y).re := by
    rw [hdot_eq]
    have hre_pos : 0 < x.re * y.re := mul_pos hx_re hy_re
    by_cases hxn : sx < 0
    · by_cases hyn : sy < 0
      · have : 0 ≤ sx * sy := mul_nonneg_of_nonpos_of_nonpos hxn.le hyn.le
        have : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
        linarith
      · have hy0 : 0 ≤ sy := le_of_not_gt hyn
        have h1 : -(κ * ‖x‖) * sy ≤ sx * sy := mul_le_mul_of_nonneg_right hsx_lo.le hy0
        have h2 : -(κ * ‖x‖) * ‖y‖ ≤ -(κ * ‖x‖) * sy :=
          mul_le_mul_of_nonpos_left hsy_hi (neg_nonpos.mpr (mul_nonneg hκ0 (norm_nonneg x)))
        linarith [show -(κ * ‖x‖ * ‖y‖) = -(κ * ‖x‖) * ‖y‖ by ring]
    · have hx0 : 0 ≤ sx := le_of_not_gt hxn
      by_cases hyn : sy < 0
      · have h1 : -(κ * ‖y‖) * sx ≤ sy * sx := mul_le_mul_of_nonneg_right hsy_lo.le hx0
        have h2 : -(κ * ‖y‖) * ‖x‖ ≤ -(κ * ‖y‖) * sx :=
          mul_le_mul_of_nonpos_left hsx_hi (neg_nonpos.mpr (mul_nonneg hκ0 (norm_nonneg y)))
        linarith [show -(κ * ‖x‖ * ‖y‖) = -(κ * ‖y‖) * ‖x‖ by ring,
          show sy * sx = sx * sy by ring]
      · have hy0 : 0 ≤ sy := le_of_not_gt hyn
        have : 0 ≤ sx * sy := mul_nonneg hx0 hy0
        have : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
        linarith
  have hz_re : ((a : ℂ) * x + (b : ℂ) * y).re = a * x.re + b * y.re := by
    simp [Complex.add_re, Complex.mul_re]
  have hz_side : Hilbert16.AdditiveA.sideIm upper ((a : ℂ) * x + (b : ℂ) * y) =
      a * sx + b * sy := by
    cases upper <;> simp [sx, sy, Hilbert16.AdditiveA.sideIm, Complex.add_im, Complex.mul_im]; ring
  have hre_pos : 0 < a * x.re + b * y.re := by
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [ha1, hb0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx_re.le)
        (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy_re)
  have hcone_z : -(κ * (a * x.re + b * y.re)) < a * sx + b * sy := by
    have hx_p : 0 < sx + κ * x.re := by dsimp [sx]; linarith
    have hy_p : 0 < sy + κ * y.re := by dsimp [sy]; linarith
    have hsum : 0 < a * (sx + κ * x.re) + b * (sy + κ * y.re) := by
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        rw [ha1, hb0]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx_p.le)
          (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy_p)
    linarith [show a * (sx + κ * x.re) + b * (sy + κ * y.re) =
      (a * sx + b * sy) + κ * (a * x.re + b * y.re) by ring]
  have hnorm_hi : ‖(a : ℂ) * x + (b : ℂ) * y‖ ≤ R_high := by
    calc ‖(a : ℂ) * x + (b : ℂ) * y‖
        ≤ ‖(a : ℂ) * x‖ + ‖(b : ℂ) * y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R_high + b * R_high := add_le_add (mul_le_mul_of_nonneg_left hx_hi ha)
          (mul_le_mul_of_nonneg_left hy_hi hb)
      _ = (a + b) * R_high := by ring
      _ = R_high := by rw [hab, one_mul]
  have hnorm_lo : 3 / 5 * R_low ≤ ‖(a : ℂ) * x + (b : ℂ) * y‖ := by
    have hcombo : ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * (a * b) * (x * starRingEnd ℂ y).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      have hcr : (((a : ℂ) * x) * starRingEnd ℂ ((b : ℂ) * y)).re =
          (a * b) * (x * starRingEnd ℂ y).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hcr]; ring
    have hcross : 2 * (a * b) * (-(κ * ‖x‖ * ‖y‖)) ≤ 2 * (a * b) * (x * starRingEnd ℂ y).re :=
      mul_le_mul_of_nonneg_left hdot.le (by positivity)
    have hsq1 : (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) ≤
        ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 := by
      rw [hcombo]
      have h0 : 0 ≤ κ * (a * ‖x‖ - b * ‖y‖) ^ 2 := mul_nonneg hκ0 (sq_nonneg _)
      linarith [show (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * (a * b) * (-(κ * ‖x‖ * ‖y‖))) -
        (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) = κ * (a * ‖x‖ - b * ‖y‖) ^ 2 by ring]
    have hxsq : (63 / 64 * R_low) ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg x)).mpr hx_lo
    have hysq : (63 / 64 * R_low) ^ 2 ≤ ‖y‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg y)).mpr hy_lo
    have hab_sq : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
      have h0 : 0 ≤ 2 * (t - 1 / 2) ^ 2 := by positivity
      linarith [show a ^ 2 + b ^ 2 - 1 / 2 = 2 * (t - 1 / 2) ^ 2 by dsimp [a, b]; ring]
    have hsum_sq : ((63 / 64 * R_low) ^ 2) / 2 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hxsq (sq_nonneg a))
        (mul_le_mul_of_nonneg_left hysq (sq_nonneg b))
      have h2 := mul_le_mul_of_nonneg_right hab_sq (sq_nonneg (63 / 64 * R_low))
      linarith [show a ^ 2 * (63 / 64 * R_low) ^ 2 + b ^ 2 * (63 / 64 * R_low) ^ 2 =
        (a ^ 2 + b ^ 2) * (63 / 64 * R_low) ^ 2 by ring,
        show (1 / 2) * (63 / 64 * R_low) ^ 2 = ((63 / 64 * R_low) ^ 2) / 2 by ring]
    have hsq_final : (3 / 5 * R_low) ^ 2 ≤ ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 := by
      have hfac : (3 / 5 * R_low) ^ 2 ≤ (1 - κ) * (((63 / 64 * R_low) ^ 2) / 2) := by
        have h1 : (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) ≤
            (1 - κ) * (((63 / 64 * R_low) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) (by norm_num))
        have h2 : (3 / 5 * R_low) ^ 2 ≤ (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) := by
          have hnn : 0 ≤ ((1 - (1 / 512 : ℝ)) * ((63 / 64) ^ 2 / 2) - (3 / 5) ^ 2) * R_low ^ 2 :=
            mul_nonneg (by norm_num) (sq_nonneg R_low)
          linarith [show (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) - (3 / 5 * R_low) ^ 2 =
            ((1 - (1 / 512 : ℝ)) * ((63 / 64) ^ 2 / 2) - (3 / 5) ^ 2) * R_low ^ 2 by ring]
        exact h2.trans h1
      exact hfac.trans ((mul_le_mul_of_nonneg_left hsum_sq (by linarith)).trans hsq1)
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_final
  refine ⟨?_, ?_, ?_, ?_, hdot⟩
  · rw [hz_eq, hz_re]; exact hre_pos
  · rw [hz_eq, hz_re, hz_side]; exact hcone_z
  · rw [hz_eq]; exact hnorm_lo
  · rw [hz_eq]; exact hnorm_hi

private def passagePathThreshold_local (M_path α₀ : ℝ) : ℝ :=
  max (128 * (M_path + 1) ^ 2 + 64) (Real.exp (16 * (M_path + 1) / α₀))

set_option maxHeartbeats 1600000 in
private lemma actionPath_cone_and_room_local {θ₀ s₀ α₀ M_path : ℝ}
    (hθ3 : 3 ≤ θ₀) (hM_pos : 0 < M_path) (hs₀ : 2 * M_path + 1 ≤ s₀)
    (hα_pos : 0 < α₀) (hα_sm : 2 * α₀ ≤ 1 / 512)
    (upper : Bool) {q Q δ : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hQ_cut : passagePathThreshold_local M_path α₀ < ‖Q‖)
    (hδ : ‖δ‖ < 1 / 1024) :
    let S_step := (M_path : ℂ) * Complex.log Q
    ‖S_step‖ ≤ ‖Q‖ / 4 ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      0 < (additiveBActionPath M_path q Q τ).re ∧
      -(2 * α₀ * (additiveBActionPath M_path q Q τ).re) <
        Hilbert16.AdditiveA.sideIm upper (additiveBActionPath M_path q Q τ) ∧
      3 / 5 * ‖q‖ ≤ ‖additiveBActionPath M_path q Q τ‖ ∧
      ‖additiveBActionPath M_path q Q τ‖ ≤ 5 / 4 * ‖Q‖ ∧
      (q, δ, additiveBActionPath M_path q Q τ) ∈ Hilbert16.AdditiveA.inverseActionRoom ∧
      ‖additiveBActionPathDeriv M_path q Q τ‖ ≤ 18 * (1 + ‖Q‖)) := by
  rcases hqQ with ⟨hq_re_θ, h3qQ, hslope_log, hq_side, hQ_side⟩
  have hq_re_pos : 0 < q.re := by linarith
  have hq_norm_pos : 0 < ‖q‖ := lt_of_lt_of_le hq_re_pos (Complex.re_le_norm q)
  have hQ_gt1 : 128 * (M_path + 1) ^ 2 + 64 < ‖Q‖ :=
    lt_of_le_of_lt (le_max_left _ _) hQ_cut
  have hQ_gt2 : Real.exp (16 * (M_path + 1) / α₀) < ‖Q‖ :=
    lt_of_le_of_lt (le_max_right _ _) hQ_cut
  have hQ_pos : 0 < ‖Q‖ := by linarith [sq_nonneg (M_path + 1)]
  let L := Real.log ‖Q‖
  have hL_large : 16 * (M_path + 1) / α₀ < L := by
    have h := Real.log_lt_log (Real.exp_pos _) hQ_gt2
    rwa [Real.log_exp] at h
  have hL_gt4 : 4 < L := by
    have : 4 < 16 * (M_path + 1) / α₀ := by
      rw [lt_div_iff₀ hα_pos]
      linarith
    linarith
  have hQ_re_gt : (2 * M_path + 1) * L < Q.re := by
    have h1 : (2 * M_path + 1) * L ≤ s₀ * L := mul_le_mul_of_nonneg_right hs₀ (by linarith)
    linarith [Complex.sub_re Q q]
  have hML_pos : 0 < M_path * L := mul_pos hM_pos (by linarith)
  have h2ML : 2 * (M_path * L) + L = (2 * M_path + 1) * L := by ring
  have hQ_re_pos : 0 < Q.re := by linarith
  let S_step : ℂ := (M_path : ℂ) * Complex.log Q
  have hS_re : S_step.re = M_path * L := by
    simp [S_step, L, Complex.mul_re, Complex.log_re]
  have hS_im_abs : |S_step.im| ≤ M_path * Real.pi := by
    have him : S_step.im = M_path * (Complex.log Q).im := by simp [S_step, Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hM_pos, Complex.log_im]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi Q) hM_pos.le
  have hlog_sub : L ≤ 8 * (M_path + 1) + ‖Q‖ / (8 * (M_path + 1)) := by
    let C := 8 * (M_path + 1)
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hdiv_pos : 0 < ‖Q‖ / C := div_pos hQ_pos hC_pos
    have h1 : Real.log C ≤ C - 1 := Real.log_le_sub_one_of_pos hC_pos
    have h2 : Real.log (‖Q‖ / C) ≤ ‖Q‖ / C - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hsplit : L = Real.log C + Real.log (‖Q‖ / C) := by
      dsimp [L]
      rw [← Real.log_mul hC_pos.ne' hdiv_pos.ne', mul_div_cancel₀ _ hC_pos.ne']
    linarith
  have hS_norm : ‖S_step‖ ≤ ‖Q‖ / 4 := by
    have hnorm_sum : ‖S_step‖ ≤ |S_step.re| + |S_step.im| := by
      have hsq : ‖S_step‖ ^ 2 ≤ (|S_step.re| + |S_step.im|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hnn : 0 ≤ 2 * |S_step.re| * |S_step.im| := by positivity
        have h1 := sq_abs S_step.re
        have h2 := sq_abs S_step.im
        linarith [show (|S_step.re| + |S_step.im|) ^ 2 =
            |S_step.re| ^ 2 + |S_step.im| ^ 2 + 2 * |S_step.re| * |S_step.im| by ring,
          show S_step.re ^ 2 = S_step.re * S_step.re by ring,
          show S_step.im ^ 2 = S_step.im * S_step.im by ring]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [hS_re, abs_of_pos hML_pos] at hnorm_sum
    have hMpi4 : M_path * Real.pi ≤ 4 * M_path :=
      (mul_le_mul_of_nonneg_left Real.pi_le_four hM_pos.le).trans_eq (mul_comm _ _)
    have hML : M_path * L + 4 * M_path ≤ (M_path + 1) * L + 4 * (M_path + 1) := by linarith
    have hmul : (M_path + 1) * L ≤ 8 * (M_path + 1) ^ 2 + ‖Q‖ / 8 := by
      have h := mul_le_mul_of_nonneg_left hlog_sub (by positivity : 0 ≤ M_path + 1)
      have hdiv : (M_path + 1) * (‖Q‖ / (8 * (M_path + 1))) = ‖Q‖ / 8 := by
        have hne : M_path + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith [show (M_path + 1) * (8 * (M_path + 1) + ‖Q‖ / (8 * (M_path + 1))) =
        8 * (M_path + 1) ^ 2 + (M_path + 1) * (‖Q‖ / (8 * (M_path + 1))) by ring]
    have hsq_M : 4 * (M_path + 1) ≤ 4 * (M_path + 1) ^ 2 + 4 := by
      have : 0 ≤ 4 * M_path ^ 2 + 4 * M_path + 4 := by positivity
      linarith [show 4 * (M_path + 1) ^ 2 + 4 - 4 * (M_path + 1) =
        4 * M_path ^ 2 + 4 * M_path + 4 by ring]
    linarith
  have hMpi_lt : M_path * Real.pi < (α₀ / 4) * (M_path * L) ∧ M_path * Real.pi < (α₀ / 4) * Q.re := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hαL : 16 * (M_path + 1) < L * α₀ := (div_lt_iff₀ hα_pos).mp hL_large
    have h16 : 16 < α₀ * L := by linarith
    have h1 : M_path * Real.pi < M_path * 4 := mul_lt_mul_of_pos_left hpi4 hM_pos
    have h2 : M_path * 4 < (α₀ / 4) * (M_path * L) := by
      have h := mul_lt_mul_of_pos_left h16 hM_pos
      linarith [show M_path * (α₀ * L) = 4 * ((α₀ / 4) * (M_path * L)) by ring]
    have h3 : (α₀ / 4) * (M_path * L) < (α₀ / 4) * Q.re :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    exact ⟨h1.trans h2, (h1.trans h2).trans h3⟩
  -- Check the 4 corners: q, U = q + S_step, V = Q - S_step, Q
  let U := q + S_step
  let V := Q - S_step
  have hS_re_pos : 0 < S_step.re := by rw [hS_re]; exact hML_pos
  have hS_cone : -(2 * α₀ * S_step.re) < Hilbert16.AdditiveA.sideIm upper S_step := by
    have habs : |Hilbert16.AdditiveA.sideIm upper S_step| ≤ M_path * Real.pi := by
      cases upper <;> simpa [Hilbert16.AdditiveA.sideIm] using hS_im_abs
    have hαML : 0 < α₀ * (M_path * L) := mul_pos hα_pos hML_pos
    rw [hS_re]
    linarith [(abs_le.mp habs).1, hMpi_lt.1,
      show α₀ / 4 * (M_path * L) = (1 / 4) * (α₀ * (M_path * L)) by ring,
      show 2 * α₀ * (M_path * L) = 2 * (α₀ * (M_path * L)) by ring]
  have hq_cone2 : -(2 * α₀ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
    have : -(2 * α₀ * q.re) < -(α₀ * q.re) := by linarith [mul_pos hα_pos hq_re_pos]
    exact this.trans hq_side
  have hQ_cone2 : -(2 * α₀ * Q.re) < Hilbert16.AdditiveA.sideIm upper Q := by
    have : -(2 * α₀ * Q.re) < -(α₀ * Q.re) := by linarith [mul_pos hα_pos hQ_re_pos]
    exact this.trans hQ_side
  have hU_re : 0 < U.re := by simp [U, Complex.add_re]; linarith
  have hU_cone : -(2 * α₀ * U.re) < Hilbert16.AdditiveA.sideIm upper U := by
    have hU_im : Hilbert16.AdditiveA.sideIm upper U =
        Hilbert16.AdditiveA.sideIm upper q + Hilbert16.AdditiveA.sideIm upper S_step := by
      cases upper <;> simp [U, Hilbert16.AdditiveA.sideIm, Complex.add_im]; ring
    rw [hU_im]; simp only [U, Complex.add_re]; linarith
  have hU_lo : 63 / 64 * ‖q‖ ≤ ‖U‖ := by
    have hdot_qS := (cone_segment_bounds_local (by positivity) hα_sm (le_refl (0 : ℝ)) hq_re_pos
      hS_re_pos hq_cone2 hS_cone (by simp) (by simp)
      (le_max_left ‖q‖ ‖S_step‖) (le_max_right ‖q‖ ‖S_step‖) ⟨le_rfl, zero_le_one⟩).2.2.2.2
    have hU_sq : ‖U‖ ^ 2 = ‖q‖ ^ 2 + ‖S_step‖ ^ 2 + 2 * (q * starRingEnd ℂ S_step).re := by
      dsimp [U]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    have hsq_lo : (63 / 64 * ‖q‖) ^ 2 ≤ ‖U‖ ^ 2 := by
      rw [hU_sq]
      have hcross : 2 * (-(2 * α₀ * ‖q‖ * ‖S_step‖)) ≤ 2 * (q * starRingEnd ℂ S_step).re :=
        mul_le_mul_of_nonneg_left hdot_qS.le (by norm_num)
      have h1 : 0 ≤ 2 * α₀ * (‖q‖ - ‖S_step‖) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have h2 : 0 ≤ (1 - 2 * α₀) * ‖S_step‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ ((1 - 2 * α₀) - (63 / 64) ^ 2) * ‖q‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [show ‖q‖ ^ 2 + ‖S_step‖ ^ 2 + 2 * (-(2 * α₀ * ‖q‖ * ‖S_step‖)) - (63 / 64 * ‖q‖) ^ 2 =
        2 * α₀ * (‖q‖ - ‖S_step‖) ^ 2 + (1 - 2 * α₀) * ‖S_step‖ ^ 2 +
          ((1 - 2 * α₀) - (63 / 64) ^ 2) * ‖q‖ ^ 2 by ring]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg U)).mp hsq_lo
  have hU_hi : ‖U‖ ≤ 5 / 4 * ‖Q‖ := by
    calc ‖U‖ ≤ ‖q‖ + ‖S_step‖ := norm_add_le _ _
      _ ≤ 5 / 4 * ‖Q‖ := by linarith
  have hV_re : 0 < V.re := by
    simp only [V, Complex.sub_re, hS_re]
    linarith
  have hV_cone : -(2 * α₀ * V.re) < Hilbert16.AdditiveA.sideIm upper V := by
    have hV_im : Hilbert16.AdditiveA.sideIm upper V =
        Hilbert16.AdditiveA.sideIm upper Q - Hilbert16.AdditiveA.sideIm upper S_step := by
      cases upper <;> simp [V, Hilbert16.AdditiveA.sideIm, Complex.sub_im]; ring
    have habs : |Hilbert16.AdditiveA.sideIm upper S_step| ≤ M_path * Real.pi := by
      cases upper <;> simpa [Hilbert16.AdditiveA.sideIm] using hS_im_abs
    rw [hV_im]
    simp only [V, Complex.sub_re, hS_re]
    have hαL : 16 * (M_path + 1) < L * α₀ := (div_lt_iff₀ hα_pos).mp hL_large
    have hpi4 : M_path * Real.pi < M_path * 4 := mul_lt_mul_of_pos_left Real.pi_lt_four hM_pos
    have hS_lt_αL : Hilbert16.AdditiveA.sideIm upper S_step < α₀ * L := by
      linarith [(abs_le.mp habs).2, hpi4, hαL, hM_pos]
    have hgap : Q.re + L < 2 * (Q.re - M_path * L) := by linarith [hQ_re_gt, h2ML]
    have hmul_gap : α₀ * (Q.re + L) < α₀ * (2 * (Q.re - M_path * L)) :=
      mul_lt_mul_of_pos_left hgap hα_pos
    have hQ_side' : -(α₀ * Q.re) < Hilbert16.AdditiveA.sideIm upper Q := hQ_side
    linarith [hS_lt_αL, hmul_gap, hQ_side',
      show α₀ * (Q.re + L) = α₀ * Q.re + α₀ * L by ring,
      show α₀ * (2 * (Q.re - M_path * L)) = 2 * α₀ * (Q.re - M_path * L) by ring]
  have hV_lo : 63 / 64 * ‖q‖ ≤ ‖V‖ := by
    have htri : ‖Q‖ - ‖S_step‖ ≤ ‖V‖ := norm_sub_norm_le Q S_step
    linarith
  have hV_hi : ‖V‖ ≤ 5 / 4 * ‖Q‖ := by
    calc ‖V‖ ≤ ‖Q‖ + ‖S_step‖ := norm_sub_le _ _
      _ ≤ 5 / 4 * ‖Q‖ := by linarith
  refine ⟨hS_norm, ?_⟩
  intro τ hτ
  obtain ⟨_, _, _, _, hstep_Icc, _⟩ := smoothStep_Icc_and_deriv_local
  have hseg : 0 < (additiveBActionPath M_path q Q τ).re ∧
      -(2 * α₀ * (additiveBActionPath M_path q Q τ).re) <
        Hilbert16.AdditiveA.sideIm upper (additiveBActionPath M_path q Q τ) ∧
      3 / 5 * ‖q‖ ≤ ‖additiveBActionPath M_path q Q τ‖ ∧
      ‖additiveBActionPath M_path q Q τ‖ ≤ 5 / 4 * ‖Q‖ := by
    unfold additiveBActionPath
    split_ifs with h1 h2
    · have hs_mem := (hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith⟩).1
      have hc := cone_segment_bounds_local (by positivity) hα_sm (norm_nonneg q) hq_re_pos hU_re
        hq_cone2 hU_cone (by linarith) hU_lo (by linarith) hU_hi hs_mem
      have heq : q + (smoothStep (3 * τ) : ℂ) * (U - q) =
          q + (smoothStep (3 * τ) : ℂ) * S_step := by dsimp [U]; ring
      rw [heq] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · have hs_mem := (hstep_Icc (3 * τ - 1) ⟨by linarith, by linarith⟩).1
      have hc := cone_segment_bounds_local (by positivity) hα_sm (norm_nonneg q) hU_re hV_re
        hU_cone hV_cone hU_lo hV_lo hU_hi hV_hi hs_mem
      have heq : U + (smoothStep (3 * τ - 1) : ℂ) * (V - U) =
          (q + S_step) + (smoothStep (3 * τ - 1) : ℂ) * (Q - q - 2 * S_step) := by
        dsimp [U, V]; ring
      rw [heq] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · have hs_mem := (hstep_Icc (3 * τ - 2) ⟨by linarith, by linarith [hτ.2]⟩).1
      have hc := cone_segment_bounds_local (by positivity) hα_sm (norm_nonneg q) hV_re hQ_re_pos
        hV_cone hQ_cone2 hV_lo (by linarith) hV_hi (by linarith) hs_mem
      have heq : V + (smoothStep (3 * τ - 2) : ℂ) * (Q - V) =
          (Q - S_step) + (smoothStep (3 * τ - 2) : ℂ) * S_step := by dsimp [V]; ring
      rw [heq] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  rcases hseg with ⟨hA_re, hA_cone, hA_lo, hA_hi⟩
  have hroom : (q, δ, additiveBActionPath M_path q Q τ) ∈ Hilbert16.AdditiveA.inverseActionRoom := by
    have hdot_Aq := (cone_segment_bounds_local (by positivity) hα_sm (le_refl (0 : ℝ)) hA_re hq_re_pos
      hA_cone hq_cone2 (by simp) (by simp) (le_max_left _ _) (le_max_right _ _)
      ⟨le_rfl, zero_le_one⟩).2.2.2.2
    refine ⟨by linarith, by linarith, ?_⟩
    show -(‖additiveBActionPath M_path q Q τ‖ * ‖q‖ / 2) <
      (additiveBActionPath M_path q Q τ * starRingEnd ℂ q).re
    have hAq_pos : 0 < ‖additiveBActionPath M_path q Q τ‖ * ‖q‖ :=
      mul_pos (by linarith) hq_norm_pos
    have hcmp : 2 * α₀ * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖) <
        (1 / 2) * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖) :=
      mul_lt_mul_of_pos_right (by linarith) hAq_pos
    linarith [show -(2 * α₀ * ‖additiveBActionPath M_path q Q τ‖ * ‖q‖) =
      -(2 * α₀ * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖)) by ring]
  have hspeed : ‖additiveBActionPathDeriv M_path q Q τ‖ ≤ 18 * (1 + ‖Q‖) := by
    unfold additiveBActionPathDeriv
    split_ifs with h1 h2
    · have hs_d := (hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith⟩).2
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc 3 * |smoothStepDeriv (3 * τ)| * ‖S_step‖
          ≤ (9 / 2) * (‖Q‖ / 4) := mul_le_mul (by linarith) hS_norm (norm_nonneg _) (by norm_num)
        _ ≤ 18 * (1 + ‖Q‖) := by linarith
    · have hs_d := (hstep_Icc (3 * τ - 1) ⟨by linarith, by linarith⟩).2
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have hmid_norm : ‖Q - q - 2 * S_step‖ ≤ 2 * ‖Q‖ := by
        calc ‖Q - q - 2 * S_step‖
            ≤ ‖Q - q‖ + ‖(2 : ℂ) * S_step‖ := norm_sub_le _ _
          _ ≤ (‖Q‖ + ‖q‖) + 2 * ‖S_step‖ :=
              add_le_add (norm_sub_le Q q) (by rw [norm_mul, Complex.norm_ofNat])
          _ ≤ 2 * ‖Q‖ := by linarith
      calc 3 * |smoothStepDeriv (3 * τ - 1)| * ‖Q - q - 2 * S_step‖
          ≤ (9 / 2) * (2 * ‖Q‖) := mul_le_mul (by linarith) hmid_norm (norm_nonneg _) (by norm_num)
        _ ≤ 18 * (1 + ‖Q‖) := by linarith
    · have hs_d := (hstep_Icc (3 * τ - 2) ⟨by linarith, by linarith [hτ.2]⟩).2
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc 3 * |smoothStepDeriv (3 * τ - 2)| * ‖S_step‖
          ≤ (9 / 2) * (‖Q‖ / 4) := mul_le_mul (by linarith) hS_norm (norm_nonneg _) (by norm_num)
        _ ≤ 18 * (1 + ‖Q‖) := by linarith
  exact ⟨hA_re, hA_cone, hA_lo, hA_hi, hroom, hspeed⟩

set_option maxHeartbeats 1600000 in
private lemma passagePath_polygon_and_deriv_local (G : AdditiveLateralGeometry)
    {θ₀ s₀ α₀ M_path R : ℝ}
    (hθ3 : 3 ≤ θ₀) (hM_pos : 0 < M_path) (hs₀ : 2 * M_path + 1 ≤ s₀)
    (hα_pos : 0 < α₀) (hα_tilt : 2 * α₀ ≤ G.tilt / 64) (hα_sm : 2 * α₀ ≤ 1 / 512)
    (upper : Bool) {q Q δ : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hQ_cut : passagePathThreshold_local M_path α₀ < ‖Q‖)
    (hδ_sm : ‖δ‖ < 1 / 1024) (hδ_tilt : ‖δ‖ < G.tilt / 1000)
    (hQR : ‖Q‖ ≤ 8 * R) :
    additiveBPassagePath M_path q δ Q 0 = q ∧
    additiveBPassagePath M_path q δ Q 1 = Hilbert16.AdditiveA.inverseAction (q, δ, Q) ∧
    AdditiveA.complexAction q δ (Hilbert16.AdditiveA.inverseAction (q, δ, Q)) = Q ∧
    ‖Hilbert16.AdditiveA.inverseAction (q, δ, Q) - Q‖ ≤ ‖Q‖ / 64 ∧
    ContinuousOn (additiveBPassagePath M_path q δ Q) (Icc 0 1) ∧
    ContinuousOn (additiveBPassagePathDeriv M_path q δ Q) (Icc 0 1) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1,
      additiveBPassagePath M_path q δ Q τ ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper ∧
      additiveBPassagePath M_path q δ Q τ ∈ Complex.slitPlane ∧
      (0 < (additiveBPassagePath M_path q δ Q τ).re ∨
        0 < Hilbert16.AdditiveA.sideIm upper (additiveBPassagePath M_path q δ Q τ)) ∧
      ‖q‖ / 2 ≤ ‖additiveBPassagePath M_path q δ Q τ‖ ∧
      ‖additiveBPassagePath M_path q δ Q τ‖ ≤ 2 * ‖Q‖ ∧
      ‖additiveBPassagePathDeriv M_path q δ Q τ‖ ≤ 36 * (1 + ‖Q‖) ∧
      HasDerivWithinAt (additiveBPassagePath M_path q δ Q)
        (additiveBPassagePathDeriv M_path q δ Q τ) (Icc 0 1) τ := by
  obtain ⟨hs0, hs1, hsd0, hsd1, hstep_Icc, hstep_deriv⟩ := smoothStep_Icc_and_deriv_local
  obtain ⟨hS_norm, hact⟩ :=
    actionPath_cone_and_room_local hθ3 hM_pos hs₀ hα_pos hα_sm upper hqQ hQ_cut hδ_sm
  have hq_re_pos : 0 < q.re := lt_trans (by linarith) hqQ.1
  have hq_norm_pos : 0 < ‖q‖ := lt_of_lt_of_le hq_re_pos (Complex.re_le_norm q)
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_norm_pos
  have h16R_pos : 0 < 16 * R := by linarith [hqQ.2.1]
  have hw0 : additiveBPassagePath M_path q δ Q 0 = q := by
    have hA0 : additiveBActionPath M_path q Q 0 = q := by
      unfold additiveBActionPath
      simp [hs0]
    have hr0 := (hact 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
    rw [hA0] at hr0
    unfold additiveBPassagePath
    rw [hA0]
    refine ((Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, q) hr0).2.2 q
      (by simp; positivity) ?_).symm
    simp [div_self hq_ne]
  have hA1 : additiveBActionPath M_path q Q 1 = Q := by
    unfold additiveBActionPath
    have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
    have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
    simp only [h1, h2, ↓reduceIte]
    have h3 : (3 : ℝ) * 1 - 2 = 1 := by ring
    rw [h3, hs1]
    push_cast
    ring
  have hw1 : additiveBPassagePath M_path q δ Q 1 = Hilbert16.AdditiveA.inverseAction (q, δ, Q) := by
    unfold additiveBPassagePath
    rw [hA1]
  have hp_act : AdditiveA.complexAction q δ (Hilbert16.AdditiveA.inverseAction (q, δ, Q)) = Q := by
    have hr1 := (hact 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
    rw [hA1] at hr1
    exact (Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, Q) hr1).1
  have hp_near : ‖Hilbert16.AdditiveA.inverseAction (q, δ, Q) - Q‖ ≤ ‖Q‖ / 64 := by
    have hr1 := (hact 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
    rw [hA1] at hr1
    have hn16 := (Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, Q) hr1).2.1
    change ‖Hilbert16.AdditiveA.inverseAction (q, δ, Q) - Q‖ ≤ 16 * ‖δ‖ * ‖Q‖ at hn16
    have : 16 * ‖δ‖ * ‖Q‖ ≤ 16 * (1 / 1024) * ‖Q‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Q)
    linarith
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1,
      additiveBPassagePath M_path q δ Q τ ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper ∧
      additiveBPassagePath M_path q δ Q τ ∈ Complex.slitPlane ∧
      (0 < (additiveBPassagePath M_path q δ Q τ).re ∨
        0 < Hilbert16.AdditiveA.sideIm upper (additiveBPassagePath M_path q δ Q τ)) ∧
      ‖q‖ / 2 ≤ ‖additiveBPassagePath M_path q δ Q τ‖ ∧
      ‖additiveBPassagePath M_path q δ Q τ‖ ≤ 2 * ‖Q‖ ∧
      ‖additiveBPassagePathDeriv M_path q δ Q τ‖ ≤ 36 * (1 + ‖Q‖) ∧
      1 / 2 ≤ ‖1 + δ * q / additiveBPassagePath M_path q δ Q τ‖ := by
    intro τ hτ
    obtain ⟨hA_re, hA_cone, hA_lo, hA_hi, hroom, hA_speed⟩ := hact τ hτ
    let A := additiveBActionPath M_path q Q τ
    let w := additiveBPassagePath M_path q δ Q τ
    obtain ⟨heq, hnear16, _⟩ := Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, A) hroom
    change w + δ * q * Complex.log (w / q) = A at heq
    change ‖w - A‖ ≤ 16 * ‖δ‖ * ‖A‖ at hnear16
    have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
      have : 16 * ‖δ‖ * ‖A‖ ≤ 16 * (1 / 1024) * ‖A‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)
      linarith
    have hq_cone2 : -(2 * α₀ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
      have : -(2 * α₀ * q.re) < -(α₀ * q.re) := by linarith [mul_pos hα_pos hq_re_pos]
      exact this.trans hqQ.2.2.2.1
    have hδ_im : |δ.im| < G.tilt / 1000 :=
      lt_of_le_of_lt (Complex.abs_im_le_norm δ) hδ_tilt
    obtain ⟨hsec_obs, hsec_side⟩ :=
      Hilbert16.AdditiveA.passage_sector G.tilt_positive G.tilt_small
        (by positivity : 0 < 2 * α₀) hα_tilt le_rfl upper hq_re_pos hq_cone2 hA_re hA_cone hA_lo
        hδ_sm hδ_im hδ_tilt.le heq hnear
    have hobs : G.obstacle * ‖q‖ - G.tilt * |w.re| < (if upper then w.im else -w.im) := by
      change G.obstacle * ‖q‖ - G.tilt * |w.re| < Hilbert16.AdditiveA.sideIm upper w
      have hobs_lt : G.obstacle * ‖q‖ < (G.tilt / 4) * ‖q‖ :=
        mul_lt_mul_of_pos_right G.obstacle_small hq_norm_pos
      have ht_lt : (G.tilt / 4) * ‖q‖ < (5 / 16 * G.tilt) * ‖q‖ :=
        mul_lt_mul_of_pos_right (by linarith [G.tilt_positive]) hq_norm_pos
      linarith
    have hw_lo : ‖q‖ / 2 ≤ ‖w‖ := by
      have h := norm_sub_norm_le A w
      rw [norm_sub_rev] at h
      linarith
    have hw_hi : ‖w‖ ≤ 2 * ‖Q‖ := by
      have htri : ‖w‖ - ‖A‖ ≤ ‖w - A‖ := norm_sub_norm_le w A
      linarith [norm_nonneg Q]
    have hpoly : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper :=
      Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large
        h16R_pos (by linarith) hobs
    have hside_or : 0 < w.re ∨ 0 < Hilbert16.AdditiveA.sideIm upper w :=
      hsec_side.imp id And.left
    have hslit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases hside_or with hre | him
      · exact Or.inl hre
      · right
        intro h0
        cases upper <;> simp [Hilbert16.AdditiveA.sideIm, h0] at him
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (half_pos hq_norm_pos) hw_lo
    have hquot_small : ‖δ * q / w‖ ≤ 1 / 512 := by
      rw [norm_div, norm_mul, div_le_iff₀ hw_pos]
      calc ‖δ‖ * ‖q‖ ≤ (1 / 1024) * (2 * ‖w‖) :=
            mul_le_mul hδ_sm.le (by linarith) (norm_nonneg q) (by norm_num)
        _ = 1 / 512 * ‖w‖ := by ring
    have hdenom_lo : 1 / 2 ≤ ‖1 + δ * q / w‖ := by
      have h1 : (1 : ℝ) = ‖(1 + δ * q / w) - δ * q / w‖ := by simp
      have h2 : ‖(1 + δ * q / w) - δ * q / w‖ ≤ ‖1 + δ * q / w‖ + ‖δ * q / w‖ := norm_sub_le _ _
      linarith
    have hspeed_w : ‖additiveBPassagePathDeriv M_path q δ Q τ‖ ≤ 36 * (1 + ‖Q‖) := by
      unfold additiveBPassagePathDeriv
      change ‖additiveBActionPathDeriv M_path q Q τ / (1 + δ * q / w)‖ ≤ 36 * (1 + ‖Q‖)
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hdenom_lo)]
      calc ‖additiveBActionPathDeriv M_path q Q τ‖
          ≤ 18 * (1 + ‖Q‖) := hA_speed
        _ = 36 * (1 + ‖Q‖) * (1 / 2) := by ring
        _ ≤ 36 * (1 + ‖Q‖) * ‖1 + δ * q / w‖ :=
            mul_le_mul_of_nonneg_left hdenom_lo (by linarith [norm_nonneg Q])
    exact ⟨hpoly, hslit, hside_or, hw_lo, hw_hi, hspeed_w, hdenom_lo⟩
  -- 3-piece derivative and continuity gluing along [0, 1/3], [1/3, 2/3], [2/3, 1]
  have hnear_inv : ∀ p ∈ Hilbert16.AdditiveA.inverseActionRoom,
      ‖Hilbert16.AdditiveA.inverseAction p - p.2.2‖ ≤ ‖p.2.2‖ / 4 := by
    intro p hp
    have h16 := (Hilbert16.AdditiveA.inverseAction_spec.2 p hp).2.1
    calc ‖Hilbert16.AdditiveA.inverseAction p - p.2.2‖
        ≤ 16 * ‖p.2.1‖ * ‖p.2.2‖ := h16
      _ ≤ 16 * (1 / 64) * ‖p.2.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1.le (by norm_num)) (norm_nonneg _)
      _ = ‖p.2.2‖ / 4 := by ring
  have hpiece : ∀ (a b k : ℝ) (A₀ dA : ℂ),
      Icc a b ⊆ Icc (0 : ℝ) 1 →
      (∀ σ ∈ Icc a b,
        additiveBActionPath M_path q Q σ = A₀ + (smoothStep (3 * σ - k) : ℂ) * dA) →
      (∀ σ ∈ Icc a b,
        additiveBActionPathDeriv M_path q Q σ =
          (3 * smoothStepDeriv (3 * σ - k) : ℂ) * dA) →
      ContinuousOn (additiveBActionPathDeriv M_path q Q) (Icc a b) ∧
      ∀ τ ∈ Icc a b,
        HasDerivWithinAt (additiveBPassagePath M_path q δ Q)
          (additiveBPassagePathDeriv M_path q δ Q τ) (Icc a b) τ := by
    intro a b k A₀ dA hsub h_eq_act h_eq_der
    refine ⟨?_, ?_⟩
    · have hcont_model : Continuous (fun σ : ℝ =>
          (3 * smoothStepDeriv (3 * σ - k) : ℂ) * dA) := by
        unfold smoothStepDeriv
        fun_prop
      exact hcont_model.continuousOn.congr fun σ hσ => h_eq_der σ hσ
    · intro τ hτ
      let s₀ : ℝ := smoothStep (3 * τ - k)
      have hact_s₀ : A₀ + (s₀ : ℂ) * ((A₀ + dA) - A₀) = additiveBActionPath M_path q Q τ := by
        rw [add_sub_cancel_left, ← h_eq_act τ hτ]
      have hroom_s₀ :
          (q, δ, A₀ + (s₀ : ℂ) * ((A₀ + dA) - A₀)) ∈ Hilbert16.AdditiveA.inverseActionRoom := by
        rw [hact_s₀]
        exact (hact τ (hsub hτ)).2.2.2.2.1
      have hinv := (Hilbert16.AdditiveA.hasDerivAt_inverseAction
        Hilbert16.AdditiveA.inverseAction_spec.1
        (fun p hp => (Hilbert16.AdditiveA.inverseAction_spec.2 p hp).1)
        hnear_inv hroom_s₀).2
      have hlin : HasDerivAt (fun σ : ℝ => 3 * σ - k) 3 τ := by
        simpa using ((hasDerivAt_id τ).const_mul (3 : ℝ)).sub_const k
      have hstep_τ : HasDerivAt (smoothStep ∘ fun σ : ℝ => 3 * σ - k)
          (smoothStepDeriv (3 * τ - k) * 3) τ :=
        HasDerivAt.comp τ (hstep_deriv (3 * τ - k)) hlin
      have hcomp := (hinv.scomp τ hstep_τ).hasDerivWithinAt (s := Icc a b)
      have hfun_eq : ∀ σ ∈ Icc a b,
          additiveBPassagePath M_path q δ Q σ =
            Hilbert16.AdditiveA.inverseAction
              (q, δ, A₀ + (smoothStep (3 * σ - k) : ℂ) * ((A₀ + dA) - A₀)) := by
        intro σ hσ
        unfold additiveBPassagePath
        rw [add_sub_cancel_left, h_eq_act σ hσ]
      refine (hcomp.congr hfun_eq (hfun_eq τ hτ)).congr_deriv ?_
      rw [Complex.real_smul, hact_s₀, add_sub_cancel_left]
      unfold additiveBPassagePathDeriv additiveBPassagePath
      rw [h_eq_der τ hτ]
      push_cast
      ring
  let S_step : ℂ := (M_path : ℂ) * Complex.log Q
  have hp1 := hpiece 0 (1 / 3) 0 q S_step
    (fun σ hσ => ⟨hσ.1, by linarith [hσ.2]⟩)
    (fun σ hσ => by unfold additiveBActionPath; simp only [hσ.2, ↓reduceIte, sub_zero, S_step])
    (fun σ hσ => by
      unfold additiveBActionPathDeriv
      simp only [hσ.2, ↓reduceIte, sub_zero, S_step])
  have hp2 := hpiece (1 / 3) (2 / 3) 1 (q + S_step) (Q - q - 2 * S_step)
    (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    (fun σ hσ => by
      unfold additiveBActionPath
      split_ifs with h1 h2
      · have hσ_eq : σ = 1 / 3 := le_antisymm h1 hσ.1
        rw [hσ_eq]
        have c1 : (3 : ℝ) * (1 / 3) = 1 := by ring
        have c2 : (3 : ℝ) * (1 / 3) - 1 = 0 := by ring
        rw [c2, c1, hs1, hs0]
        push_cast; dsimp only [S_step]; ring
      · rfl
      · exfalso; exact h2 hσ.2)
    (fun σ hσ => by
      unfold additiveBActionPathDeriv
      split_ifs with h1 h2
      · have hσ_eq : σ = 1 / 3 := le_antisymm h1 hσ.1
        rw [hσ_eq]
        have c1 : (3 : ℝ) * (1 / 3) = 1 := by ring
        have c2 : (3 : ℝ) * (1 / 3) - 1 = 0 := by ring
        rw [c2, c1, hsd1, hsd0]
        push_cast; ring
      · rfl
      · exfalso; exact h2 hσ.2)
  have hp3 := hpiece (2 / 3) 1 2 (Q - S_step) S_step
    (fun σ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
    (fun σ hσ => by
      unfold additiveBActionPath
      split_ifs with h1 h2
      · exfalso; linarith [hσ.1]
      · have hσ_eq : σ = 2 / 3 := le_antisymm h2 hσ.1
        rw [hσ_eq]
        have h31 : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
        have h32 : (3 : ℝ) * (2 / 3) - 2 = 0 := by ring
        rw [h31, h32, hs1, hs0]
        push_cast; dsimp only [S_step]; ring
      · rfl)
    (fun σ hσ => by
      unfold additiveBActionPathDeriv
      split_ifs with h1 h2
      · exfalso; linarith [hσ.1]
      · have hσ_eq : σ = 2 / 3 := le_antisymm h2 hσ.1
        rw [hσ_eq]
        have h31 : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
        have h32 : (3 : ℝ) * (2 / 3) - 2 = 0 := by ring
        rw [h31, h32, hsd1, hsd0]
        push_cast; ring
      · rfl)
  have hderiv_023 :=
    hasDerivWithinAt_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 ≤ 2 / 3)
      hp1.2 hp2.2
  have hderiv_all :=
    hasDerivWithinAt_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      hderiv_023 hp3.2
  have hw_cont : ContinuousOn (additiveBPassagePath M_path q δ Q) (Icc 0 1) :=
    fun τ hτ => (hderiv_all τ hτ).continuousWithinAt
  have hA'_cont : ContinuousOn (additiveBActionPathDeriv M_path q Q) (Icc 0 1) :=
    continuousOn_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      (continuousOn_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 ≤ 2 / 3)
        hp1.1 hp2.1)
      hp3.1
  have hw'_cont : ContinuousOn (additiveBPassagePathDeriv M_path q δ Q) (Icc 0 1) := by
    unfold additiveBPassagePathDeriv
    refine hA'_cont.div (continuousOn_const.add (continuousOn_const.div hw_cont ?_)) ?_
    · intro τ hτ
      have hw_lo := (hpt τ hτ).2.2.2.1
      exact norm_pos_iff.mp (lt_of_lt_of_le (half_pos hq_norm_pos) hw_lo)
    · intro τ hτ
      have hden_lo := (hpt τ hτ).2.2.2.2.2.2
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_lo)
  refine ⟨hw0, hw1, hp_act, hp_near, hw_cont, hw'_cont, fun τ hτ => ?_⟩
  obtain ⟨hp_poly, hp_slit, hp_side, hp_lo, hp_hi, hp_sp, _⟩ := hpt τ hτ
  exact ⟨hp_poly, hp_slit, hp_side, hp_lo, hp_hi, hp_sp, hderiv_all τ hτ⟩

set_option maxHeartbeats 1600000 in
private lemma passagePointB_mem_parameterDomain_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) {c' θ : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool)
    {q Q w u : ℂ} {R : ℝ} {y : AdditiveBBoundedPoint S}
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hQ_pos : 0 < ‖Q‖) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hw : w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) :
    passagePointB S q Q w y u ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper ‖q‖ (16 * R) := by
  obtain ⟨hprof64, hpar64, _, _⟩ := commonRadii_inside_transformation_local P
  have hθG : T.geometry.threshold < additiveBChargeTheta0 Pc :=
    lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  have hα_tilt : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 :=
    calc additiveBChargeAngle0 Pc
        ≤ Pc.angle / 2 := min_le_left _ _
      _ ≤ Pc.angle := half_le_self Pc.angle_positive.le
      _ ≤ T.geometry.tilt / 64 := Pc.angle_small
  have hα_sm : additiveBChargeAngle0 Pc ≤ 1 / 512 := by
    have h : additiveBChargeAngle0 Pc ≤ 1 / 1024 := min_le_right _ _
    linarith
  obtain ⟨_, h4qR, hq_inner, _⟩ :=
    innerClock_mem_innerRoom_local T.geometry upper hθG (le_max_left _ _)
      hα_tilt hα_sm hq hqR
  have h16R_pos : 0 < 16 * R := by linarith [norm_nonneg q]
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeRoomFraction_le_inv4096 _)
  have hc'_anchor : c' * roomSlowAnchorFactor (additiveBRoomData S) ≤ 1 / 2048 := by
    obtain ⟨h1, h2, h3, h4⟩ := roomFactors_pos (additiveBRoomData S)
    have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
      linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
    have hden_pos : 0 < 2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) := by nlinarith
    have hc_le : c' ≤ 1 / (2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio)) := by
      rw [additiveBChargeRoomFraction_explicit] at hcc
      exact hcc.trans (min_le_right _ _)
    rw [le_div_iff₀ hden_pos] at hc_le
    nlinarith
  rcases hy with ⟨hy_δ, hy_χ, _, _, _, hy_η⟩
  have hm_le_prof : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤
      P.profileRadius := (min_le_left _ _).trans (min_le_left _ _)
  have hy_δ_prof : ‖y.1‖ < 7 / 4 * c' * P.profileRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_δ) (by nlinarith)
  have hy_χ_prof : ‖y.2.1‖ < 7 / 4 * c' * P.profileRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_χ) (by nlinarith)
  refine ⟨hq_inner, Or.inl (Or.inl hw), ⟨?_, ?_⟩, hu⟩
  · rw [pi_norm_lt_iff T.profileRadius_positive]
    intro i
    have hslot_left : (passagePointB S q Q w y u).1.2.2 (Fin.castAdd S.ordinaryDimension i) =
        Fin.append
          (fun j : Fin S.slow.count =>
            if 0 < S.slow.exponent j then
              y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
            else y.2.1 j)
          (fun _ : Fin 1 => y.1) i := by
      simp [passagePointB, Fin.append_left]
    rw [hslot_left]
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight, Fin.append_left]
      simp only [Fin.append_left, hw_eq]
      by_cases hpos : 0 < S.slow.exponent j
      · simp only [hpos, ↓reduceIte]
        let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
        have hrj_pos : 0 < rj := Rat.cast_pos.mpr hpos
        have hexp_norm : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)‖ =
            Real.exp (-rj * Real.log ‖Q‖) := by
          rw [Complex.norm_exp]
          congr 1
          have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
          simp [rj, Complex.mul_re, Complex.log_re]
        have hrpow_norm : ‖(Real.rpow (16 * R) rj : ℂ)‖ = Real.exp (Real.log (16 * R) * rj) := by
          change ‖(((16 * R : ℝ) ^ rj : ℝ) : ℂ)‖ = Real.exp (Real.log (16 * R) * rj)
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg h16R_pos.le rj),
            Real.rpow_def_of_pos h16R_pos rj]
        have hprod_exp : Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj) ≤
            Real.rpow 128 |rj| := by
          change Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj) ≤ (128 : ℝ) ^ |rj|
          rw [← Real.exp_add, abs_of_pos hrj_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 128) rj]
          apply Real.exp_le_exp.mpr
          have hsub : -rj * Real.log ‖Q‖ + Real.log (16 * R) * rj =
              rj * Real.log (16 * R / ‖Q‖) := by
            rw [Real.log_div h16R_pos.ne' hQ_pos.ne']
            ring
          rw [hsub]
          have hdiv_le : 16 * R / ‖Q‖ ≤ 128 := (div_le_iff₀ hQ_pos).mpr (by linarith)
          have hlog_le : Real.log (16 * R / ‖Q‖) ≤ Real.log 128 :=
            Real.log_le_log (div_pos h16R_pos hQ_pos) hdiv_le
          exact (mul_le_mul_of_nonneg_left hlog_le hrj_pos.le).trans_eq (mul_comm _ _)
        have hfac_le : Real.rpow 128 |rj| ≤ roomSlowAnchorFactor (additiveBRoomData S) := by
          unfold roomSlowAnchorFactor additiveBRoomData
          dsimp only
          have hmem : Real.rpow 128 |rj| ≤
              ∑ l : Fin S.slow.count, Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)| :=
            Finset.single_le_sum
              (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
              (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          linarith
        have hj_norm : ‖y.2.1 j‖ ≤ 7 / 4 * c' * P.profileRadius :=
          (norm_le_pi_norm y.2.1 j).trans hy_χ_prof.le
        rw [norm_mul, norm_mul, hexp_norm]
        change ‖y.2.1 j‖ * Real.exp (-rj * Real.log ‖Q‖) * ‖(Real.rpow (16 * R) rj : ℂ)‖ < _
        rw [hrpow_norm, mul_assoc]
        calc ‖y.2.1 j‖ * (Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj))
            ≤ (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor (additiveBRoomData S) :=
              mul_le_mul hj_norm (hprod_exp.trans hfac_le)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                (mul_nonneg (mul_nonneg (by norm_num) hc'.le) P.profileRadius_positive.le)
          _ = 7 / 4 * P.profileRadius * (c' * roomSlowAnchorFactor (additiveBRoomData S)) := by ring
          _ ≤ 7 / 4 * P.profileRadius * (1 / 2048) :=
              mul_le_mul_of_nonneg_left hc'_anchor (mul_nonneg (by norm_num) P.profileRadius_positive.le)
          _ < T.profileRadius := by linarith [P.profileRadius_positive]
      · simp only [hpos, ↓reduceIte, mul_one]
        exact (norm_le_pi_norm y.2.1 j).trans_lt
          (hy_χ_prof.trans (by nlinarith [P.profileRadius_positive]))
    · have hw_eq : additiveSlowWeight S.slow (Fin.natAdd S.slow.count k) = -1 := by
        simp [additiveSlowWeight, Fin.append_right]
      have hnot_pos : ¬ (0 : ℚ) < -1 := by norm_num
      simp only [Fin.append_right, hw_eq, hnot_pos, ↓reduceIte, mul_one]
      exact hy_δ_prof.trans (by nlinarith [P.profileRadius_positive])
  · have hslot_right : (fun i : Fin S.ordinaryDimension =>
        (passagePointB S q Q w y u).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
        y.2.2.2.2.2 := by
      funext i; simp [passagePointB, Fin.append_right]
    rw [hslot_right]
    exact hy_η.trans (by nlinarith [P.ordinaryRadius_positive])

set_option maxHeartbeats 1600000 in
private lemma boundedBox_radii_bounds_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ‖y.1‖ < 1 / 1024 ∧
    ‖y.1‖ < T.geometry.tilt / 1000 ∧
    ‖y.2.2.1‖ < T.fastRadius ∧
    ‖y.2.2.2.1‖ < T.fastRadius ∧
    ‖y.2.2.2.1‖ * roomOuterRightFactor (additiveBRoomData S) < T.fastRadius ∧
    ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 16 := by
  obtain ⟨_, _, hstate64, hfast2⟩ := commonRadii_inside_transformation_local P
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeRoomFraction_le_inv4096 _)
  have hc'_out : c' * roomOuterRightFactor (additiveBRoomData S) ≤ 1 / 2048 := by
    obtain ⟨h1, h2, h3, h4⟩ := roomFactors_pos (additiveBRoomData S)
    have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
      linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
    have hden_pos : 0 < 2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) := by nlinarith
    have hc_le : c' ≤ 1 / (2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio)) := by
      rw [additiveBChargeRoomFraction_explicit] at hcc
      exact hcc.trans (min_le_right _ _)
    rw [le_div_iff₀ hden_pos] at hc_le
    nlinarith
  rcases hy with ⟨hy_δ, _, hy_e, hy_d, hy_z, _⟩
  have hm_tilt : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤ T.geometry.tilt :=
    min_le_right _ _
  have hm_fast : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤
      A.formal.fastRadius := (min_le_left _ _).trans (min_le_right _ _)
  have h74_pos : (0 : ℝ) ≤ 7 / 4 * c' := by positivity
  have hy_δ_tilt : ‖y.1‖ < T.geometry.tilt / 1000 := by
    have h1 : ‖y.1‖ < 7 / 4 * c' * T.geometry.tilt :=
      lt_of_lt_of_le (by simpa [mul_assoc] using hy_δ) (mul_le_mul_of_nonneg_left hm_tilt h74_pos)
    have h2 : 7 / 4 * c' < 1 / 1000 := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 T.geometry.tilt_positive
    linarith
  have hy_δ_sm : ‖y.1‖ < 1 / 1024 := by
    linarith [T.geometry.tilt_small, T.geometry.tilt_positive]
  have hy_e_fast : ‖y.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_e) (mul_le_mul_of_nonneg_left hm_fast h74_pos)
  have hy_d_fast : ‖y.2.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_d) (mul_le_mul_of_nonneg_left hm_fast h74_pos)
  have hfast_bound : 7 / 4 * c' * A.formal.fastRadius < T.fastRadius := by
    have h1 : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 A.formal.fastRadius_positive.le
    linarith [A.formal.fastRadius_positive]
  have hd_out : ‖y.2.2.2.1‖ * roomOuterRightFactor (additiveBRoomData S) < T.fastRadius := by
    have hfac_pos : 0 < roomOuterRightFactor (additiveBRoomData S) := by
      linarith [(roomFactors_pos (additiveBRoomData S)).2.2.1]
    calc ‖y.2.2.2.1‖ * roomOuterRightFactor (additiveBRoomData S)
        ≤ (7 / 4 * c' * A.formal.fastRadius) * roomOuterRightFactor (additiveBRoomData S) :=
          mul_le_mul_of_nonneg_right hy_d_fast.le hfac_pos.le
      _ = (7 / 4 * A.formal.fastRadius) * (c' * roomOuterRightFactor (additiveBRoomData S)) := by ring
      _ ≤ (7 / 4 * A.formal.fastRadius) * (1 / 2048) :=
          mul_le_mul_of_nonneg_left hc'_out (mul_nonneg (by norm_num) A.formal.fastRadius_positive.le)
      _ < T.fastRadius := by linarith [A.formal.fastRadius_positive]
  have hz_in : ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 16 := by
    have h1 : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 P.ordinaryRadius_positive.le
    linarith [P.ordinaryRadius_positive]
  exact ⟨hy_δ_sm, hy_δ_tilt, hy_e_fast.trans hfast_bound, hy_d_fast.trans hfast_bound,
    hd_out, hz_in⟩

private def explicitMixedMajorantConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  T.stateRadius +
    (∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
    (∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
    (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i))

private lemma explicitMixedMajorantConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < explicitMixedMajorantConst T K := by
  unfold explicitMixedMajorantConst
  have h1 : 0 ≤ ∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) :=
    Finset.sum_nonneg fun m _ => mul_nonneg
      (tsum_nonneg fun n => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h2 : 0 ≤ ∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun n _ => mul_nonneg
      (tsum_nonneg fun m => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h3 : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith [T.stateRadius_positive]

private def explicitDummyPowerBound (S : AdditiveBSpec) : ℕ :=
  Nat.ceil (passageMargin (additiveBRoomData S))

private def explicitDummyRadiusExp (S : AdditiveBSpec) (K : ℕ) : ℕ :=
  explicitDummyPowerBound S * (K + 1) + 1

private def explicitDriftMajorantConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  1 + ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
    T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)

private lemma explicitDriftMajorantConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < explicitDriftMajorantConst T K := by
  unfold explicitDriftMajorantConst
  have h : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith

private def explicitDummyRadiusConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  min (1 / 8)
    (min (T.stateRadius / (128 * explicitMixedMajorantConst T K))
      (T.stateRadius / (576 * explicitDriftMajorantConst T K))) /
    (2 : ℝ) ^ (explicitDummyRadiusExp S K)

private lemma explicitDummyRadiusConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < explicitDummyRadiusConst T K := by
  unfold explicitDummyRadiusConst
  have hm := explicitMixedMajorantConst_pos T K
  have hd := explicitDriftMajorantConst_pos T K
  have hs := T.stateRadius_positive
  refine div_pos (lt_min (by norm_num) (lt_min (div_pos hs (by positivity))
    (div_pos hs (by positivity)))) (pow_pos (by norm_num) _)

private def explicitDummyRadius {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) : ℝ :=
  explicitDummyRadiusConst T K / (1 + ‖Q‖) ^ (explicitDummyRadiusExp S K)

private lemma explicitDummyRadius_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < explicitDummyRadius T K Q := by
  unfold explicitDummyRadius
  exact div_pos (explicitDummyRadiusConst_pos T K) (pow_pos (by linarith [norm_nonneg Q]) _)

set_option maxHeartbeats 1600000 in
private lemma explicitDummyRadius_scaled_bounds_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) {Q w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q)) :
    let Λ := min (1 / 4)
      (min (T.stateRadius / (64 * explicitMixedMajorantConst T K))
        (T.stateRadius / (288 * explicitDriftMajorantConst T K)))
    (2 * (1 + ‖Q‖)) ^ (explicitDummyRadiusExp S K) * ‖w‖ ≤ Λ ∧
    (2 * (1 + ‖Q‖)) ^ (explicitDummyPowerBound S) * ‖w‖ ≤ Λ ∧
    ‖w‖ ≤ 1 / 4 ∧
    (4 * explicitMixedMajorantConst T K) * ((2 * (1 + ‖Q‖)) ^ (explicitDummyPowerBound S) * ‖w‖) ≤
      T.stateRadius / 16 ∧
    (36 * explicitDriftMajorantConst T K) * ((2 * (1 + ‖Q‖)) ^ (explicitDummyRadiusExp S K) * ‖w‖) ≤
      T.stateRadius / 8 := by
  intro Λ
  have hw_lt : ‖w‖ < 2 * explicitDummyRadius T K Q := by simpa [Metric.mem_ball] using hw
  have h1Q_pos : 0 < 1 + ‖Q‖ := by linarith [norm_nonneg Q]
  have h2_1Q_ge1 : 1 ≤ 2 * (1 + ‖Q‖) := by linarith [norm_nonneg Q]
  have hΛ_eq : (2 * (1 + ‖Q‖)) ^ (explicitDummyRadiusExp S K) * (2 * explicitDummyRadius T K Q) = Λ := by
    unfold explicitDummyRadius explicitDummyRadiusConst Λ
    rw [mul_pow]
    have hpow2_ne : ((2 : ℝ) ^ (explicitDummyRadiusExp S K)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpowQ_ne : ((1 + ‖Q‖) ^ (explicitDummyRadiusExp S K)) ≠ 0 := pow_ne_zero _ h1Q_pos.ne'
    have hmin_two :
        2 * min (1 / 8)
          (min (T.stateRadius / (128 * explicitMixedMajorantConst T K))
            (T.stateRadius / (576 * explicitDriftMajorantConst T K))) =
        min (1 / 4)
          (min (T.stateRadius / (64 * explicitMixedMajorantConst T K))
            (T.stateRadius / (288 * explicitDriftMajorantConst T K))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      · norm_num
      · congr 1 <;> ring
    calc (2 : ℝ) ^ explicitDummyRadiusExp S K * (1 + ‖Q‖) ^ explicitDummyRadiusExp S K *
          (2 * (min (1 / 8)
            (min (T.stateRadius / (128 * explicitMixedMajorantConst T K))
              (T.stateRadius / (576 * explicitDriftMajorantConst T K))) /
            (2 : ℝ) ^ explicitDummyRadiusExp S K / (1 + ‖Q‖) ^ explicitDummyRadiusExp S K))
        = 2 * min (1 / 8)
            (min (T.stateRadius / (128 * explicitMixedMajorantConst T K))
              (T.stateRadius / (576 * explicitDriftMajorantConst T K))) := by
          field_simp [hpow2_ne, hpowQ_ne]
      _ = _ := hmin_two
  have h1 : (2 * (1 + ‖Q‖)) ^ (explicitDummyRadiusExp S K) * ‖w‖ ≤ Λ := by
    rw [← hΛ_eq]
    exact mul_le_mul_of_nonneg_left hw_lt.le (by positivity)
  have hexp_le : explicitDummyPowerBound S ≤ explicitDummyRadiusExp S K := by
    unfold explicitDummyRadiusExp
    nlinarith
  have h2 : (2 * (1 + ‖Q‖)) ^ (explicitDummyPowerBound S) * ‖w‖ ≤ Λ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2_1Q_ge1 hexp_le) (norm_nonneg w)).trans h1
  have hΛ_14 : Λ ≤ 1 / 4 := min_le_left _ _
  have hΛ_mix : Λ ≤ T.stateRadius / (64 * explicitMixedMajorantConst T K) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hΛ_dr : Λ ≤ T.stateRadius / (288 * explicitDriftMajorantConst T K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hw_le : ‖w‖ ≤ (2 * (1 + ‖Q‖)) ^ (explicitDummyPowerBound S) * ‖w‖ := by
    have hp1 : 1 ≤ (2 * (1 + ‖Q‖)) ^ (explicitDummyPowerBound S) := one_le_pow₀ h2_1Q_ge1
    nlinarith [norm_nonneg w]
  have hm_pos := explicitMixedMajorantConst_pos T K
  have hd_pos := explicitDriftMajorantConst_pos T K
  have hmix_mul : (4 * explicitMixedMajorantConst T K) * Λ ≤ T.stateRadius / 16 := by
    have h64 : 0 < 64 * explicitMixedMajorantConst T K := by positivity
    have := (le_div_iff₀ h64).mp hΛ_mix
    linarith
  have hdr_mul : (36 * explicitDriftMajorantConst T K) * Λ ≤ T.stateRadius / 8 := by
    have h288 : 0 < 288 * explicitDriftMajorantConst T K := by positivity
    have := (le_div_iff₀ h288).mp hΛ_dr
    linarith
  exact ⟨h1, h2, hw_le.trans (h2.trans hΛ_14),
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hmix_mul,
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hdr_mul⟩

private lemma ceil_fastPower_le_explicitDummyPowerBound_local (S : AdditiveBSpec) :
    (∀ j : Fin S.left.count, Nat.ceil |((S.leftPower j : ℚ) : ℝ)| ≤ explicitDummyPowerBound S) ∧
    (∀ j : Fin S.right.count, Nat.ceil |((S.rightPower j : ℚ) : ℝ)| ≤ explicitDummyPowerBound S) := by
  refine ⟨fun j => Nat.ceil_mono ?_, fun j => Nat.ceil_mono ?_⟩
  · unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : |((S.leftPower j : ℚ) : ℝ)| ≤ ∑ l, |((S.leftPower l : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun l : Fin S.left.count => |((S.leftPower l : ℚ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ l, |((S.rightPower l : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : 0 ≤ ∑ l, |((S.leftPower l : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : |((S.rightPower j : ℚ) : ℝ)| ≤ ∑ l, |((S.rightPower l : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun l : Fin S.right.count => |((S.rightPower l : ℚ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith

set_option maxHeartbeats 1600000 in
private lemma dummyFastProfiles_bounds_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ)
    {q Q w_path p : ℂ} (hq3 : 3 < ‖q‖) (hqQ : 3 * ‖q‖ < ‖Q‖)
    (hw_lo : ‖q‖ / 2 ≤ ‖w_path‖) (hw_hi : ‖w_path‖ ≤ 2 * ‖Q‖)
    (hp_near : ‖p - Q‖ ≤ ‖Q‖ / 64)
    {e : ComplexSpace S.left.count} {d : ComplexSpace S.right.count}
    (he : ‖e‖ < T.fastRadius) (hd : ‖d‖ < T.fastRadius)
    (hd_out : ‖d‖ * roomOuterRightFactor (additiveBRoomData S) < T.fastRadius) :
    AnalyticOnNhd ℂ (fun w => innerRightProfilesB S q Q d w) Set.univ ∧
    AnalyticOnNhd ℂ (fun w => outerLeftProfilesB S q p e w) Set.univ ∧
    ‖outerRightProfilesB S Q w_path d‖ ≤
      T.fastRadius * (2 * (1 + ‖Q‖)) ^ (explicitDummyPowerBound S) ∧
    ‖outerRightProfilesB S Q p d‖ < T.fastRadius ∧
    ∀ w ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q),
      ‖innerRightProfilesB S q Q d w‖ ≤ T.fastRadius / 4 ∧
      (4 * explicitMixedMajorantConst T K / T.fastRadius) *
        ‖innerRightProfilesB S q Q d w‖ ≤ T.stateRadius / 16 ∧
      ‖outerLeftProfilesB S q w_path e w‖ ≤
        T.fastRadius * (2 * (1 + ‖Q‖)) ^ (explicitDummyPowerBound S) * ‖w‖ ∧
      ‖outerLeftProfilesB S q p e w‖ ≤ T.fastRadius / 4 ∧
      (4 * explicitMixedMajorantConst T K / T.fastRadius) *
        ‖outerLeftProfilesB S q p e w‖ ≤ T.stateRadius / 16 := by
  obtain ⟨hceil_L, hceil_R⟩ := ceil_fastPower_le_explicitDummyPowerBound_local S
  have hfast_pos : 0 < T.fastRadius := T.fastRadius_positive
  have hq_ne : q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
  have hw_pos : 0 < ‖w_path‖ := by linarith
  have hw_ne : w_path ≠ 0 := norm_pos_iff.mp hw_pos
  have hp_lo : 63 / 64 * ‖Q‖ ≤ ‖p‖ := by
    have h := norm_sub_norm_le Q p
    rw [norm_sub_rev] at h
    linarith
  have hp_hi : ‖p‖ ≤ 65 / 64 * ‖Q‖ := by
    have h := norm_sub_norm_le p Q
    linarith
  have hp_pos : 0 < ‖p‖ := by linarith
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  let B := 2 * (1 + ‖Q‖)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg Q]
  have han_in : AnalyticOnNhd ℂ (fun w => innerRightProfilesB S q Q d w) Set.univ := by
    intro w _
    rw [analyticAt_pi_iff]
    intro j
    unfold innerRightProfilesB
    exact analyticAt_const.mul (analyticAt_id.pow _)
  have han_out : AnalyticOnNhd ℂ (fun w => outerLeftProfilesB S q p e w) Set.univ := by
    intro w _
    rw [analyticAt_pi_iff]
    intro j
    unfold outerLeftProfilesB
    exact analyticAt_const.mul (analyticAt_id.pow _)
  have hR_path : ‖outerRightProfilesB S Q w_path d‖ ≤
      T.fastRadius * B ^ (explicitDummyPowerBound S) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold outerRightProfilesB
    rw [norm_mul]
    have hexp := (norm_exp_rat_mul_log_sub_le_local hw_ne hQ_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.rightPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_R j))
    exact mul_le_mul ((norm_le_pi_norm d j).trans hd.le) hexp (norm_nonneg _)
      T.fastRadius_positive.le
  have hR_end : ‖outerRightProfilesB S Q p d‖ < T.fastRadius := by
    have hle : ‖outerRightProfilesB S Q p d‖ ≤
        ‖d‖ * roomOuterRightFactor (additiveBRoomData S) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg d)
        (by linarith [(roomFactors_pos (additiveBRoomData S)).2.2.1]))).mpr fun j => ?_
      unfold outerRightProfilesB
      rw [norm_mul]
      let νj : ℝ := ((S.rightPower j : ℚ) : ℝ)
      have hexp_re : (((S.rightPower j : ℚ) : ℂ) * (Complex.log p - Complex.log Q)).re =
          νj * (Real.log ‖p‖ - Real.log ‖Q‖) := by
        simp [νj, Complex.mul_re, Complex.sub_re, Complex.log_re]
      have hlog1 : Real.log ‖p‖ - Real.log ‖Q‖ ≤ Real.log 2 := by
        have h := Real.log_le_log hp_pos (by linarith : ‖p‖ ≤ 2 * ‖Q‖)
        rw [Real.log_mul (by norm_num) hQ_pos.ne'] at h
        linarith
      have hlog2 : Real.log ‖Q‖ - Real.log ‖p‖ ≤ Real.log 2 := by
        have h := Real.log_le_log hQ_pos (by linarith : ‖Q‖ ≤ 2 * ‖p‖)
        rw [Real.log_mul (by norm_num) hp_pos.ne'] at h
        linarith
      have habs : |Real.log ‖p‖ - Real.log ‖Q‖| ≤ Real.log 2 := abs_le.mpr ⟨by linarith, hlog1⟩
      have hexp_le : ‖Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log p - Complex.log Q))‖ ≤
          roomOuterRightFactor (additiveBRoomData S) := by
        rw [Complex.norm_exp, hexp_re]
        have hprod : νj * (Real.log ‖p‖ - Real.log ‖Q‖) ≤ Real.log (Real.rpow 2 |νj|) := by
          change νj * (Real.log ‖p‖ - Real.log ‖Q‖) ≤ Real.log ((2 : ℝ) ^ |νj|)
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.log_exp, mul_comm (Real.log 2)]
          exact (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left habs (abs_nonneg _)))
        have h1 : Real.exp (νj * (Real.log ‖p‖ - Real.log ‖Q‖)) ≤ Real.rpow 2 |νj| :=
          (Real.exp_le_exp.mpr hprod).trans_eq (Real.exp_log (Real.rpow_pos_of_pos (by norm_num) _))
        have h2 : Real.rpow 2 |νj| ≤ roomOuterRightFactor (additiveBRoomData S) := by
          unfold roomOuterRightFactor additiveBRoomData
          dsimp only
          have hs : Real.rpow 2 |νj| ≤
              ∑ l : Fin S.right.count, Real.rpow 2 |((S.rightPower l : ℚ) : ℝ)| :=
            Finset.single_le_sum
              (f := fun l : Fin S.right.count => Real.rpow 2 |((S.rightPower l : ℚ) : ℝ)|)
              (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          linarith
        exact h1.trans h2
      exact mul_le_mul (norm_le_pi_norm d j) hexp_le (norm_nonneg _) (norm_nonneg d)
    exact lt_of_le_of_lt hle hd_out
  refine ⟨han_in, han_out, hR_path, hR_end, fun w hw => ?_⟩
  obtain ⟨_, hpow_B, hw_14, hmix_bd, _⟩ := explicitDummyRadius_scaled_bounds_local T K hw
  have hw_le1 : ‖w‖ ≤ 1 := by linarith
  have hL_gen : ∀ u : ℂ, ‖q‖ / 2 ≤ ‖u‖ → ‖u‖ ≤ 2 * ‖Q‖ →
      ‖outerLeftProfilesB S q u e w‖ ≤ T.fastRadius * B ^ (explicitDummyPowerBound S) * ‖w‖ := by
    intro u hu_lo hu_hi
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold outerLeftProfilesB
    rw [norm_mul, norm_mul, norm_pow]
    have hexp := (norm_exp_rat_mul_log_sub_le_local hu_ne hq_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.leftPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_L j))
    have hw_pow : ‖w‖ ^ S.left.weight j ≤ ‖w‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (S.left.positive j)
    exact mul_le_mul
      (mul_le_mul ((norm_le_pi_norm e j).trans he.le) hexp (norm_nonneg _) T.fastRadius_positive.le)
      hw_pow (by positivity) (by positivity)
  have h_in_raw : ‖innerRightProfilesB S q Q d w‖ ≤
      T.fastRadius * B ^ (explicitDummyPowerBound S) * ‖w‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold innerRightProfilesB
    rw [norm_mul, norm_mul, norm_pow]
    have hexp := (norm_exp_rat_mul_log_sub_le_local hq_ne hQ_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.rightPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_R j))
    have hw_pow : ‖w‖ ^ S.right.weight j ≤ ‖w‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (S.right.positive j)
    exact mul_le_mul
      (mul_le_mul ((norm_le_pi_norm d j).trans hd.le) hexp (norm_nonneg _) T.fastRadius_positive.le)
      hw_pow (by positivity) (by positivity)
  have hB_w_14 : B ^ (explicitDummyPowerBound S) * ‖w‖ ≤ 1 / 4 := by
    have hm := explicitMixedMajorantConst_pos T K
    have := hpow_B.trans (min_le_left _ _)
    exact this
  have h_in_14 : ‖innerRightProfilesB S q Q d w‖ ≤ T.fastRadius / 4 :=
    h_in_raw.trans (by
      have := mul_le_mul_of_nonneg_left hB_w_14 T.fastRadius_positive.le
      linarith)
  have h_out_p_raw : ‖outerLeftProfilesB S q p e w‖ ≤
      T.fastRadius * B ^ (explicitDummyPowerBound S) * ‖w‖ :=
    hL_gen p (by linarith) (by linarith)
  have h_out_14 : ‖outerLeftProfilesB S q p e w‖ ≤ T.fastRadius / 4 :=
    h_out_p_raw.trans (by
      have := mul_le_mul_of_nonneg_left hB_w_14 T.fastRadius_positive.le
      linarith)
  have h_in_mix : (4 * explicitMixedMajorantConst T K / T.fastRadius) *
      ‖innerRightProfilesB S q Q d w‖ ≤ T.stateRadius / 16 := by
    have hpos_r := T.fastRadius_positive
    have hm := explicitMixedMajorantConst_pos T K
    calc (4 * explicitMixedMajorantConst T K / T.fastRadius) * ‖innerRightProfilesB S q Q d w‖
        ≤ (4 * explicitMixedMajorantConst T K / T.fastRadius) *
            (T.fastRadius * (B ^ explicitDummyPowerBound S * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h_in_raw) (by positivity)
      _ = (4 * explicitMixedMajorantConst T K) * (B ^ explicitDummyPowerBound S * ‖w‖) := by
          field_simp [hpos_r.ne']
      _ ≤ T.stateRadius / 16 := hmix_bd
  have h_out_mix : (4 * explicitMixedMajorantConst T K / T.fastRadius) *
      ‖outerLeftProfilesB S q p e w‖ ≤ T.stateRadius / 16 := by
    have hpos_r := T.fastRadius_positive
    have hm := explicitMixedMajorantConst_pos T K
    calc (4 * explicitMixedMajorantConst T K / T.fastRadius) * ‖outerLeftProfilesB S q p e w‖
        ≤ (4 * explicitMixedMajorantConst T K / T.fastRadius) *
            (T.fastRadius * (B ^ explicitDummyPowerBound S * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h_out_p_raw) (by positivity)
      _ = (4 * explicitMixedMajorantConst T K) * (B ^ explicitDummyPowerBound S * ‖w‖) := by
          field_simp [hpos_r.ne']
      _ ≤ T.stateRadius / 16 := hmix_bd
  exact ⟨h_in_14, h_in_mix, hL_gen w_path hw_lo hw_hi, h_out_14, h_out_mix⟩

private lemma dummyRadius_eq_explicit {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    dummyRadius T K Q = explicitDummyRadius T K Q :=
  rfl

/-- The order-`n` Taylor coefficient of a power series whose sum is bounded by `C ‖w‖^(n+1)`
near `0` vanishes. The proof uses Cauchy's estimate on circles of radius `ρ → 0`. -/
private lemma coeff_eq_zero_of_norm_le_pow {G : ℂ → ℂ} {q : FormalMultilinearSeries ℂ ℂ ℂ}
    {r : NNReal} (hr : 0 < r) (hG : HasFPowerSeriesOnBall G q 0 r) (n : ℕ)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ w : ℂ, ‖w‖ < δ → ‖G w‖ ≤ C * ‖w‖ ^ (n + 1)) :
    q n (fun _ => 1) = 0 := by
  have key : ∀ ρ : ℝ, 0 < ρ → ρ < (r : ℝ) → ρ < δ →
      ‖q n (fun _ => 1)‖ ≤ |C| * ρ := by
    intro ρ hρ hρr hρδ
    set ρN : NNReal := Real.toNNReal ρ with hρNdef
    have hρN : (ρN : ℝ) = ρ := Real.coe_toNNReal _ hρ.le
    have hRpos : (0 : NNReal) < ρN := by
      rw [hρNdef, Real.toNNReal_pos]
      exact hρ
    have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.eball (0 : ℂ) r := by
      intro w hw
      have hw' : ‖w‖ ≤ ρ := by simpa using hw
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      calc ENNReal.ofReal ‖w‖ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hw'
        _ < (r : ENNReal) := by
          rw [ENNReal.ofReal_lt_iff_lt_toReal hρ.le (by simp)]
          simpa using hρr
    have hdiff : DifferentiableOn ℂ G (Metric.closedBall (0 : ℂ) (ρN : ℝ)) := by
      rw [hρN]
      exact fun w hw => (hG.differentiableOn w (hsub hw)).mono hsub
    have hpow : HasFPowerSeriesOnBall G (cauchyPowerSeries G 0 (ρN : ℝ)) 0 (ρN : ENNReal) :=
      hdiff.hasFPowerSeriesOnBall hRpos
    rw [hρN] at hpow
    have heq : q = cauchyPowerSeries G 0 ρ :=
      hG.hasFPowerSeriesAt.eq_formalMultilinearSeries hpow.hasFPowerSeriesAt
    rw [heq]
    have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖(z - 0)⁻¹ ^ n • (z - 0)⁻¹ • G z‖ ≤ |C| := by
      intro z hz
      have hzn : ‖z‖ = ρ := by simpa using hz
      have hz0 : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hzn
        linarith
      have hGz : ‖G z‖ ≤ |C| * ρ ^ (n + 1) := by
        have h := hC z (by rw [hzn]; exact hρδ)
        rw [hzn] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, norm_inv, hzn]
      calc ρ⁻¹ ^ n * (ρ⁻¹ * ‖G z‖) ≤ ρ⁻¹ ^ n * (ρ⁻¹ * (|C| * ρ ^ (n + 1))) := by
            gcongr
        _ = |C| * (ρ⁻¹ ^ (n + 1) * ρ ^ (n + 1)) := by ring
        _ = |C| := by rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, mul_one]
    have hint := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := ρ) hρ.le hbound
    simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
      one_pow, one_smul]
    rw [norm_smul, norm_inv]
    have h2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
    rw [h2pi]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, ρ), (z - 0)⁻¹ ^ n • (z - 0)⁻¹ • G z‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * |C|) := by
          exact mul_le_mul_of_nonneg_left hint (by positivity)
      _ = |C| * ρ := by field_simp
  by_contra hne
  have hx : 0 < ‖q n (fun _ => 1)‖ := norm_pos_iff.mpr hne
  set x := ‖q n (fun _ => 1)‖ with hxdef
  set m : ℝ := min (r : ℝ) δ with hm
  have hmpos : 0 < m := lt_min (by exact_mod_cast hr) hδ
  set ρ : ℝ := min (m / 2) (x / (2 * (|C| + 1))) with hρdef
  have hρpos : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρr : ρ < (r : ℝ) := by
    have h1 : ρ ≤ m / 2 := min_le_left _ _
    have h2 : m ≤ (r : ℝ) := min_le_left _ _
    linarith
  have hρδ' : ρ < δ := by
    have h1 : ρ ≤ m / 2 := min_le_left _ _
    have h2 : m ≤ δ := min_le_right _ _
    linarith
  have hk := key ρ hρpos hρr hρδ'
  have hle : ρ ≤ x / (2 * (|C| + 1)) := min_le_right _ _
  have h3 : |C| * ρ ≤ |C| * (x / (2 * (|C| + 1))) :=
    mul_le_mul_of_nonneg_left hle (abs_nonneg C)
  have h4 : |C| * (x / (2 * (|C| + 1))) < x := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

/-- The Cauchy Taylor coefficient is the coefficient of the Cauchy power series at `0`. -/
private lemma cauchyTaylorCoeff_eq_cauchyPowerSeries (ρ : ℝ) (f : ℂ → ℂ) (j : ℕ) :
    cauchyTaylorCoeff ρ f j = cauchyPowerSeries f 0 ρ j (fun _ => 1) := by
  have hfun : ∀ z : ℂ, z⁻¹ ^ j * (z⁻¹ * f z) = z⁻¹ ^ (j + 1) * f z := fun z => by ring
  unfold cauchyTaylorCoeff
  simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
    one_pow, one_mul, sub_zero, smul_eq_mul, hfun]

/-- Two functions, holomorphic on the closed discs of radius `ρK` and `ρN` around `0`, whose
difference is `O(‖w‖^(n+1))` near `0`, have equal order-`n` Cauchy coefficients. -/
private lemma cauchyTaylorCoeff_eq_of_norm_sub_le {FK FN : ℂ → ℂ} {ρK ρN : ℝ}
    (hρK : 0 < ρK) (hρN : 0 < ρN)
    (hK : DifferentiableOn ℂ FK (Metric.closedBall (0 : ℂ) ρK))
    (hN : DifferentiableOn ℂ FN (Metric.closedBall (0 : ℂ) ρN))
    (n : ℕ) {C δ : ℝ} (hδ : 0 < δ)
    (hdiff : ∀ w : ℂ, ‖w‖ < δ → ‖FK w - FN w‖ ≤ C * ‖w‖ ^ (n + 1)) :
    cauchyTaylorCoeff ρK FK n = cauchyTaylorCoeff ρN FN n := by
  rw [cauchyTaylorCoeff_eq_cauchyPowerSeries, cauchyTaylorCoeff_eq_cauchyPowerSeries]
  have hKp : HasFPowerSeriesOnBall FK (cauchyPowerSeries FK 0 ρK) 0 (Real.toNNReal ρK) := by
    have hd : DifferentiableOn ℂ FK (Metric.closedBall (0 : ℂ) ((Real.toNNReal ρK : NNReal) : ℝ)) := by
      rw [Real.coe_toNNReal _ hρK.le]
      exact hK
    have := hd.hasFPowerSeriesOnBall (Real.toNNReal_pos.2 hρK)
    rwa [Real.coe_toNNReal _ hρK.le] at this
  have hNp : HasFPowerSeriesOnBall FN (cauchyPowerSeries FN 0 ρN) 0 (Real.toNNReal ρN) := by
    have hd : DifferentiableOn ℂ FN (Metric.closedBall (0 : ℂ) ((Real.toNNReal ρN : NNReal) : ℝ)) := by
      rw [Real.coe_toNNReal _ hρN.le]
      exact hN
    have := hd.hasFPowerSeriesOnBall (Real.toNNReal_pos.2 hρN)
    rwa [Real.coe_toNNReal _ hρN.le] at this
  set r : NNReal := min (Real.toNNReal ρK) (Real.toNNReal ρN) with hr
  have hrpos : 0 < r := lt_min (Real.toNNReal_pos.2 hρK) (Real.toNNReal_pos.2 hρN)
  have hGp : HasFPowerSeriesOnBall (fun w => FK w - FN w)
      (cauchyPowerSeries FK 0 ρK - cauchyPowerSeries FN 0 ρN) 0 (r : ENNReal) :=
    (hKp.mono (by exact_mod_cast hrpos) (by exact_mod_cast min_le_left _ _)).sub
      (hNp.mono (by exact_mod_cast hrpos) (by exact_mod_cast min_le_right _ _))
  have hzero := coeff_eq_zero_of_norm_le_pow (by exact_mod_cast hrpos) hGp n hδ hdiff
  have hzero' : cauchyPowerSeries FK 0 ρK n (fun _ => 1) -
      cauchyPowerSeries FN 0 ρN n (fun _ => 1) = 0 := by
    simpa using hzero
  exact sub_eq_zero.1 hzero'

private lemma dummyRadius_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < dummyRadius T K Q := by
  rw [dummyRadius_eq_explicit]
  exact explicitDummyRadius_pos T K Q

private lemma gapb_box_subset {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) {c' : ℝ} (hc' : 0 ≤ c') {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := by
  rcases hy with ⟨hδ, hχ, he, hd, hz, hη⟩
  have hle : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤
      min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt :=
    min_le_left _ _
  have hrad : 7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)) ≤
      7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt) := by
    gcongr
  exact ⟨hδ.trans_le hrad, hχ.trans_le hrad, he.trans_le hrad, hd.trans_le hrad, hz, hη⟩

private lemma dummyEndpoint_differentiableOn
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K : ℕ) (R : ℝ) (q Q : ℂ)
    (hq : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
      (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper)
    (hcut : max (128 * (passageMargin (additiveBRoomData S) + 1) ^ 2 + 64)
      (Real.exp (16 * (passageMargin (additiveBRoomData S) + 1) / additiveBChargeAngle0 Pc)) < ‖Q‖)
    (y : AdditiveBBoundedPoint S)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hR1 : ‖Q‖ ≤ 4 * 2 * R) (hR2 : R ≤ 4 * 2 * ‖Q‖)
    (u : ℂ → ℝ → ℂ) (hu : IsDummyTruncatedFlow T K upper R q Q y u) :
    DifferentiableOn ℂ (fun w => dummyEndpointValue T K upper R q Q y u w)
      (Metric.closedBall (0 : ℂ) (dummyRadius T K Q)) := by
  have hy' := gapb_box_subset P hc'.le hy
  have hρ : 0 < dummyRadius T K Q := dummyRadius_pos T K Q
  obtain ⟨_, houter, _, _, _, _, _, _, _⟩ :=
    dummyFlow_regular P hc' hcc Pc upper K hq hcut hy' hR1 hR2 hu
  have hflow := (isDummyTruncatedFlow_iff T K upper R q Q y u).1 hu
  have hu1 : AnalyticOnNhd ℂ (fun w => u w 1) (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q)) :=
    hflow.2.1 1 ⟨zero_le_one, le_rfl⟩
  have hend : AnalyticOnNhd ℂ (fun w => dummyEndpointValue T K upper R q Q y u w)
      (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q)) := by
    simp_rw [dummyEndpointValue_eq]
    exact hu1.add houter
  intro z hz
  have hzball : z ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    have hzn : ‖z‖ ≤ dummyRadius T K Q := by
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hz
    linarith
  exact (hend z hzball).differentiableAt.differentiableWithinAt

private def sideLeftCharge (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) : ℕ :=
  ∑ i, S.left.weight i * m i

private def sideRightCharge (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) : ℕ :=
  ∑ i, S.right.weight i * n i

private lemma coord_le_sideLeftCharge (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (i : Fin S.left.count) : m i ≤ sideLeftCharge S m := by
  have hw : 1 ≤ S.left.weight i := S.left.positive i
  calc m i = 1 * m i := (one_mul _).symm
    _ ≤ S.left.weight i * m i := Nat.mul_le_mul_right _ hw
    _ ≤ sideLeftCharge S m :=
      Finset.single_le_sum (f := fun j => S.left.weight j * m j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma coord_le_sideRightCharge (S : AdditiveBSpec) (n : Fin S.right.count → ℕ)
    (i : Fin S.right.count) : n i ≤ sideRightCharge S n := by
  have hw : 1 ≤ S.right.weight i := S.right.positive i
  calc n i = 1 * n i := (one_mul _).symm
    _ ≤ S.right.weight i * n i := Nat.mul_le_mul_right _ hw
    _ ≤ sideRightCharge S n :=
      Finset.single_le_sum (f := fun j => S.right.weight j * n j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma mem_dummyLeftIndices_iff (S : AdditiveBSpec) (K : ℕ) (m : Fin S.left.count → ℕ) :
    m ∈ dummyLeftIndices S K ↔ sideLeftCharge S m ≤ K := by
  unfold dummyLeftIndices sideLeftCharge
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le ((coord_le_sideLeftCharge S m i).trans h)⟩,
    Finset.mem_univ _, rfl⟩

private lemma mem_dummyRightIndices_iff (S : AdditiveBSpec) (K : ℕ) (n : Fin S.right.count → ℕ) :
    n ∈ dummyRightIndices S K ↔ sideRightCharge S n ≤ K := by
  unfold dummyRightIndices sideRightCharge
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine ⟨fun i => ⟨n i, Nat.lt_succ_of_le ((coord_le_sideRightCharge S n i).trans h)⟩,
    Finset.mem_univ _, rfl⟩

private lemma dummyLeftIndices_mono (S : AdditiveBSpec) {n K : ℕ} (h : n ≤ K) :
    dummyLeftIndices S n ⊆ dummyLeftIndices S K := by
  intro m hm
  exact (mem_dummyLeftIndices_iff S K m).2 (((mem_dummyLeftIndices_iff S n m).1 hm).trans h)

private lemma dummyRightIndices_mono (S : AdditiveBSpec) {n K : ℕ} (h : n ≤ K) :
    dummyRightIndices S n ⊆ dummyRightIndices S K := by
  intro m hm
  exact (mem_dummyRightIndices_iff S K m).2 (((mem_dummyRightIndices_iff S n m).1 hm).trans h)

private lemma sideLeftCharge_append (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    additiveLeftCharge S (Fin.append m n) = sideLeftCharge S m := by
  simp [additiveLeftCharge, sideLeftCharge, Fin.append_left]

private lemma sideRightCharge_append (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    additiveRightCharge S (Fin.append m n) = sideRightCharge S n := by
  simp [additiveRightCharge, sideRightCharge, Fin.append_right]

private lemma fastMonomial_zero {k : ℕ} (m : Fin k → ℕ) :
    fastMonomial (0 : ComplexSpace k) m = if m = 0 then 1 else 0 := by
  unfold fastMonomial
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

private lemma fastMonomial_mul {k : ℕ} (A B : ComplexSpace k) (m : Fin k → ℕ) :
    fastMonomial (fun j => A j * B j) m = fastMonomial A m * fastMonomial B m := by
  unfold fastMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => mul_pow (A j) (B j) (m j)

private lemma fastMonomial_weightPow {k : ℕ} (w : Fin k → ℕ) (A : ComplexSpace k) (P : ℂ)
    (m : Fin k → ℕ) :
    fastMonomial (fun j => A j * P ^ w j) m = fastMonomial A m * P ^ (∑ j, w j * m j) := by
  unfold fastMonomial
  have hpow : ∀ j, (A j * P ^ w j) ^ m j = A j ^ m j * P ^ (w j * m j) := by
    intro j
    rw [mul_pow, pow_mul]
  simp_rw [hpow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma norm_fastMonomial_le {k : ℕ} (z : ComplexSpace k) (m : Fin k → ℕ) :
    ‖fastMonomial z m‖ ≤ ‖z‖ ^ (∑ i, m i) := by
  unfold fastMonomial
  rw [norm_prod]
  suffices h : ∀ s : Finset (Fin k), (∏ i ∈ s, ‖z i ^ m i‖) ≤ ‖z‖ ^ (∑ i ∈ s, m i) from h Finset.univ
  intro s
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z a) (m a)) ih
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (norm_nonneg z) _)

private lemma norm_weightPow_high {k : ℕ} (w : Fin k → ℕ) (A : ComplexSpace k) {P : ℂ} {r : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ r) (m : Fin k → ℕ) {N : ℕ}
    (hN : N ≤ ∑ j, w j * m j) :
    ‖fastMonomial (fun j => A j * P ^ w j) m‖ ≤
      ‖fastMonomial (fun j => A j * (r : ℂ) ^ w j) m‖ * (‖P‖ / r) ^ N := by
  rw [fastMonomial_weightPow, fastMonomial_weightPow, norm_mul, norm_mul, norm_pow, norm_pow]
  have hr0 : (0 : ℝ) ≤ r := hr.le
  have hP0 : 0 ≤ ‖P‖ := norm_nonneg _
  set charge := ∑ j, w j * m j with hcharge
  have hrc : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_nonneg hr0]
  rw [hrc]
  have hsplit : charge = (charge - N) + N := (Nat.sub_add_cancel hN).symm
  have hpow : ‖P‖ ^ charge ≤ r ^ (charge - N) * ‖P‖ ^ N := by
    calc ‖P‖ ^ charge = ‖P‖ ^ ((charge - N) + N) := by
          exact congr_arg (fun n : ℕ => ‖P‖ ^ n) hsplit
      _ = ‖P‖ ^ (charge - N) * ‖P‖ ^ N := by rw [pow_add]
      _ ≤ r ^ (charge - N) * ‖P‖ ^ N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hP _) (pow_nonneg hP0 _)
  have hrne : r ≠ 0 := hr.ne'
  have hid : r ^ charge * (‖P‖ / r) ^ N = r ^ (charge - N) * ‖P‖ ^ N := by
    have hrpow : (r ^ N) ≠ 0 := pow_ne_zero _ hrne
    calc r ^ charge * (‖P‖ / r) ^ N
        = r ^ ((charge - N) + N) * (‖P‖ / r) ^ N := by
          exact congr_arg (fun n : ℕ => r ^ n * (‖P‖ / r) ^ N) hsplit
      _ = r ^ (charge - N) * r ^ N * (‖P‖ ^ N / r ^ N) := by rw [pow_add, div_pow]
      _ = r ^ (charge - N) * (r ^ N * (‖P‖ ^ N / r ^ N)) := by ring
      _ = r ^ (charge - N) * ‖P‖ ^ N := by
          congr 1
          rw [mul_comm]
          exact div_mul_cancel₀ _ hrpow
  calc ‖fastMonomial A m‖ * ‖P‖ ^ charge
      ≤ ‖fastMonomial A m‖ * (r ^ (charge - N) * ‖P‖ ^ N) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖fastMonomial A m‖ * (r ^ charge * (‖P‖ / r) ^ N) := by rw [hid]
    _ = ‖fastMonomial A m‖ * r ^ charge * (‖P‖ / r) ^ N := by ring

private lemma leftTail_zero {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (m : Fin S.left.count → ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) :
    T.leftTail true m upper q R x 0 =
      T.transformCoefficient upper q R (Fin.append m (0 : Fin S.right.count → ℕ)) x := by
  have hH : ‖(0 : ComplexSpace S.right.count)‖ < T.fastRadius := by
    simpa using T.fastRadius_positive
  have hsum0 := T.left_tail_sum true m upper q R x (0 : ComplexSpace S.right.count) hq hR hx hH
  have hsum : HasSum (fun n : Fin S.right.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial (0 : ComplexSpace _) n)
      (T.leftTail true m upper q R x 0) := by
    simpa using hsum0
  have hfun : (fun n : Fin S.right.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial (0 : ComplexSpace _) n) =
      fun n => if n = 0 then
        T.transformCoefficient upper q R (Fin.append m (0 : Fin S.right.count → ℕ)) x else 0 := by
    ext n
    rw [fastMonomial_zero]
    split_ifs with hn
    · simp [hn]
    · simp
  rw [hfun] at hsum
  exact hsum.unique (hasSum_ite_eq (0 : Fin S.right.count → ℕ) _)

private lemma retainedTransform_zero_right {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) (E : ComplexSpace S.left.count) :
    retainedTransform T K upper q R x E 0 = T.rightTail true 0 upper q R x E := by
  classical
  unfold retainedTransform
  have hzero : (0 : Fin S.right.count → ℕ) ∈ dummyRightIndices S K :=
    (mem_dummyRightIndices_iff S K 0).2 (by simp [sideRightCharge])
  have hL : ∀ m ∈ dummyLeftIndices S K,
      T.leftTail true m upper q R x 0 =
        T.transformCoefficient upper q R (Fin.append m (0 : Fin S.right.count → ℕ)) x :=
    fun m _ => leftTail_zero T m upper hq hR hx
  have hRsum : (∑ n ∈ dummyRightIndices S K,
      T.rightTail true n upper q R x E * fastMonomial (0 : ComplexSpace S.right.count) n) =
      T.rightTail true 0 upper q R x E := by
    rw [Finset.sum_eq_single (0 : Fin S.right.count → ℕ)]
    · simp [fastMonomial_zero]
    · intro n hn hn0
      simp [fastMonomial_zero, hn0]
    · intro hnot
      exact (hnot hzero).elim
  have hD : (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
        fastMonomial (0 : ComplexSpace S.right.count) n) =
      ∑ m ∈ dummyLeftIndices S K,
        T.transformCoefficient upper q R (Fin.append m (0 : Fin S.right.count → ℕ)) x *
          fastMonomial E m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single (0 : Fin S.right.count → ℕ)]
    · simp [fastMonomial_zero]
    · intro n hn hn0
      simp [fastMonomial_zero, hn0]
    · intro hnot
      exact (hnot hzero).elim
  have hcancel : (∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x 0 * fastMonomial E m) -
      ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
          fastMonomial (0 : ComplexSpace _) n = 0 := by
    rw [hD]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun m hm => ?_)
    rw [hL m hm]
  rw [hRsum]
  have hre :
      (∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x 0 * fastMonomial E m) +
        T.rightTail true 0 upper q R x E -
        ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
            fastMonomial (0 : ComplexSpace _) n =
      ((∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x 0 * fastMonomial E m) -
        ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
            fastMonomial (0 : ComplexSpace _) n) +
        T.rightTail true 0 upper q R x E := by
    ring
  rw [hre, hcancel, zero_add]

private lemma retainedTransform_budget_sub {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K n : ℕ) (hnK : n ≤ K) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) :
    retainedTransform T K upper q R x E H - retainedTransform T n upper q R x E H =
      ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        (T.leftTail true m upper q R x H -
          ∑ k ∈ dummyRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
          fastMonomial E m +
      ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        (T.rightTail true k upper q R x E -
          ∑ m ∈ dummyLeftIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
          fastMonomial H k := by
  classical
  have hL := dummyLeftIndices_mono S hnK
  have hR := dummyRightIndices_mono S hnK
  simp only [retainedTransform]
  have hA : (∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) -
      ∑ m ∈ dummyLeftIndices S n, T.leftTail true m upper q R x H * fastMonomial E m =
      ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        T.leftTail true m upper q R x H * fastMonomial E m := by
    rw [← Finset.sum_sdiff hL]
    abel
  have hB : (∑ k ∈ dummyRightIndices S K, T.rightTail true k upper q R x E * fastMonomial H k) -
      ∑ k ∈ dummyRightIndices S n, T.rightTail true k upper q R x E * fastMonomial H k =
      ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.rightTail true k upper q R x E * fastMonomial H k := by
    rw [← Finset.sum_sdiff hR]
    abel
  have hCouter : (∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
      (∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) +
      ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k :=
    (Finset.sum_sdiff hL).symm
  have hCinner : ∀ m, (∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
      (∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) +
      ∑ k ∈ dummyRightIndices S n,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k :=
    fun m => (Finset.sum_sdiff hR).symm
  have hC : (∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) -
      ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S n,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k =
      (∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) +
      ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k := by
    rw [hCouter]
    have hinner : (∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
      ∑ m ∈ dummyLeftIndices S n,
        ((∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) +
          ∑ k ∈ dummyRightIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) := by
      refine Finset.sum_congr rfl fun m _ => hCinner m
    rw [hinner, Finset.sum_add_distrib]
    abel
  have hfactorL : (∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        T.leftTail true m upper q R x H * fastMonomial E m) -
      ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k =
      ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        (T.leftTail true m upper q R x H -
          ∑ k ∈ dummyRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
          fastMonomial E m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpull : (∑ k ∈ dummyRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
        fastMonomial E m * ∑ k ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hpull]
    ring
  have hfactorR : (∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.rightTail true k upper q R x E * fastMonomial H k) -
      ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k =
      ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        (T.rightTail true k upper q R x E -
          ∑ m ∈ dummyLeftIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
          fastMonomial H k := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull : (∑ m ∈ dummyLeftIndices S n,
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
        fastMonomial H k * ∑ m ∈ dummyLeftIndices S n,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hpull]
    ring
  -- Assemble the three differences. `abel` reorders the six summands.
  have hsix :
      ((∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
        (∑ k ∈ dummyRightIndices S K, T.rightTail true k upper q R x E * fastMonomial H k) -
        ∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
            fastMonomial H k) -
      ((∑ m ∈ dummyLeftIndices S n, T.leftTail true m upper q R x H * fastMonomial E m) +
        (∑ k ∈ dummyRightIndices S n, T.rightTail true k upper q R x E * fastMonomial H k) -
        ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S n,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
            fastMonomial H k) =
      ((∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) -
          ∑ m ∈ dummyLeftIndices S n, T.leftTail true m upper q R x H * fastMonomial E m) +
        ((∑ k ∈ dummyRightIndices S K, T.rightTail true k upper q R x E * fastMonomial H k) -
          ∑ k ∈ dummyRightIndices S n, T.rightTail true k upper q R x E * fastMonomial H k) -
        ((∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) -
          ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) := by
    abel
  rw [hsix, hA, hB, hC]
  have hgroup :
      (∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
          T.leftTail true m upper q R x H * fastMonomial E m) +
        (∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
          T.rightTail true k upper q R x E * fastMonomial H k) -
        ((∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) +
          ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) =
      ((∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
          T.leftTail true m upper q R x H * fastMonomial E m) -
        ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
            fastMonomial H k) +
        ((∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
            T.rightTail true k upper q R x E * fastMonomial H k) -
          ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) := by
    abel
  rw [hgroup, hfactorL, hfactorR]

private lemma monomial_high_fast_le {k : ℕ} (w : Fin k → ℕ) (A : ComplexSpace k) {P : ℂ} {r F : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ r)
    (hA : ‖fun j => A j * (r : ℂ) ^ w j‖ ≤ F) (m : Fin k → ℕ) {N : ℕ}
    (hN : N ≤ ∑ j, w j * m j) :
    ‖fastMonomial (fun j => A j * P ^ w j) m‖ ≤ F ^ (∑ i, m i) * (‖P‖ / r) ^ N := by
  refine (norm_weightPow_high w A hr hP m hN).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((norm_fastMonomial_le _ m).trans (pow_le_pow_left₀ (norm_nonneg _) hA _))
    (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _)

private lemma transformCoeff_le_majorant {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (upper : Bool) {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    ‖T.transformCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
  linarith [T.majorizes upper q R m n x hq hR hx,
    norm_nonneg (T.driftCoefficient upper q R (Fin.append m n) x)]

private lemma driftCoeff_le_majorant {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (upper : Bool) {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    ‖T.driftCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
  linarith [T.majorizes upper q R m n x hq hR hx,
    norm_nonneg (T.transformCoefficient upper q R (Fin.append m n) x)]

private lemma fastPow_quarter_le {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (d : ℕ) :
    (T.fastRadius / 4) ^ d ≤ T.fastRadius ^ d :=
  pow_le_pow_left₀ (div_nonneg T.fastRadius_positive.le (by norm_num))
    (by linarith [T.fastRadius_positive]) _

private lemma explicitMixedMajorant_pieces_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    (∑ m ∈ dummyLeftIndices S K,
        (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) ≤
      explicitMixedMajorantConst T K ∧
    (∑ n ∈ dummyRightIndices S K,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) ≤
      explicitMixedMajorantConst T K ∧
    (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
        T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)) ≤
      explicitMixedMajorantConst T K := by
  unfold explicitMixedMajorantConst
  have h1 : 0 ≤ ∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) :=
    Finset.sum_nonneg fun m _ => mul_nonneg
      (tsum_nonneg fun n => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h2 : 0 ≤ ∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun n _ => mul_nonneg
      (tsum_nonneg fun m => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h3 : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  exact ⟨by linarith [T.stateRadius_positive], by linarith [T.stateRadius_positive],
    by linarith [T.stateRadius_positive]⟩

/-- The tail beyond right charge `K` carries a factor `(‖P‖ / r) ^ N` once the right profile is a
weight power of `P` and the same profile at the positive scalar `r` has pi-norm at most
`fastRadius / 4`. -/
private lemma leftTail_sub_high_le {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (m : Fin S.left.count → ℕ) (K N : ℕ) (hN : N ≤ K + 1) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {A : ComplexSpace S.right.count} {P : ℂ} {r : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ r)
    (hAr : ‖fun j => A j * (r : ℂ) ^ S.right.weight j‖ ≤ T.fastRadius / 4)
    {H : ComplexSpace S.right.count}
    (hHdef : H = fun j => A j * P ^ S.right.weight j) (hH : ‖H‖ < T.fastRadius) :
    ‖T.leftTail true m upper q R x H -
        ∑ k ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖ ≤
      (∑' n : Fin S.right.count → ℕ, T.fastRadius ^ (∑ i, n i) * T.majorant m n) *
        (‖P‖ / r) ^ N := by
  classical
  have hsum0 := T.left_tail_sum true m upper q R x H hq hR hx hH
  have hsum : HasSum (fun k : Fin S.right.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k)
      (T.leftTail true m upper q R x H) := by
    simpa using hsum0
  let s := dummyRightIndices S K
  have hsplit := hsum.summable.sum_add_tsum_subtype_compl s
  have hrem : T.leftTail true m upper q R x H -
      ∑ k ∈ s, T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k =
      ∑' k : {k // k ∉ s},
        T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k := by
    have htotal := hsplit.trans hsum.tsum_eq
    rw [← htotal]
    abel
  rw [hrem]
  set ratio : ℝ := (‖P‖ / r) ^ N
  have hratio0 : 0 ≤ ratio := pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  let g : (Fin S.right.count → ℕ) → ℝ :=
    fun n => T.fastRadius ^ (∑ i, n i) * T.majorant m n
  have hg : Summable g := T.rows_summable m
  have hgnn : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg (pow_nonneg T.fastRadius_positive.le _) (T.majorant_nonnegative m n)
  have hnorm : Summable (fun k : {k // k ∉ s} =>
      ‖T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖) :=
    (hsum.summable.norm).subtype _
  have hgsub : Summable (fun k : {k // k ∉ s} => g k) := hg.subtype _
  have hscaled : Summable (fun k : {k // k ∉ s} => ratio * g k) := by
    simpa [smul_eq_mul] using hgsub.const_smul ratio
  have hpoint : ∀ k : {k // k ∉ s},
      ‖T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖ ≤ ratio * g k := by
    intro k
    have hcharge : N ≤ ∑ j, S.right.weight j * k.1 j := by
      have hgt : K < sideRightCharge S k.1 :=
        not_le.mp ((mem_dummyRightIndices_iff S K k.1).not.mp k.2)
      simpa [sideRightCharge] using hN.trans (Nat.succ_le_of_lt hgt)
    have hmaj := transformCoeff_le_majorant T upper hq hR hx m k.1
    have hmon : ‖fastMonomial H k.1‖ ≤ T.fastRadius ^ (∑ i, k.1 i) * ratio := by
      rw [hHdef]
      refine (monomial_high_fast_le (fun j => S.right.weight j) A hr hP hAr k.1 hcharge).trans ?_
      exact mul_le_mul_of_nonneg_right (fastPow_quarter_le T _) hratio0
    rw [norm_mul]
    calc ‖T.transformCoefficient upper q R (Fin.append m k.1) x‖ * ‖fastMonomial H k.1‖
        ≤ T.majorant m k.1 * (T.fastRadius ^ (∑ i, k.1 i) * ratio) :=
          mul_le_mul hmaj hmon (norm_nonneg _) (T.majorant_nonnegative m k.1)
      _ = ratio * g k.1 := by
          dsimp [g]
          ring
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  refine (hnorm.tsum_le_tsum hpoint hscaled).trans ?_
  have hfac : ∑' k : {k // k ∉ s}, ratio * g k = ratio * ∑' k : {k // k ∉ s}, g k := by
    simpa [smul_eq_mul] using hgsub.tsum_const_smul ratio
  rw [hfac, mul_comm]
  exact mul_le_mul_of_nonneg_right (Summable.tsum_subtype_le g {n | n ∉ s} hgnn hg) hratio0

/-- The tail beyond left charge `K` carries a factor `(‖P‖ / r) ^ N` once the left profile is a
weight power of `P` and the same profile at the positive scalar `r` has pi-norm at most
`fastRadius / 4`. -/
private lemma rightTail_sub_high_le {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (n : Fin S.right.count → ℕ) (K N : ℕ) (hN : N ≤ K + 1) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {A : ComplexSpace S.left.count} {P : ℂ} {r : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ r)
    (hAr : ‖fun j => A j * (r : ℂ) ^ S.left.weight j‖ ≤ T.fastRadius / 4)
    {E : ComplexSpace S.left.count}
    (hEdef : E = fun j => A j * P ^ S.left.weight j) (hE : ‖E‖ < T.fastRadius) :
    ‖T.rightTail true n upper q R x E -
        ∑ m ∈ dummyLeftIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m‖ ≤
      (∑' m : Fin S.left.count → ℕ, T.fastRadius ^ (∑ i, m i) * T.majorant m n) *
        (‖P‖ / r) ^ N := by
  classical
  have hsum0 := T.right_tail_sum true n upper q R x E hq hR hx hE
  have hsum : HasSum (fun m : Fin S.left.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m)
      (T.rightTail true n upper q R x E) := by
    simpa using hsum0
  let s := dummyLeftIndices S K
  have hsplit := hsum.summable.sum_add_tsum_subtype_compl s
  have hrem : T.rightTail true n upper q R x E -
      ∑ m ∈ s, T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m =
      ∑' m : {m // m ∉ s},
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m := by
    have htotal := hsplit.trans hsum.tsum_eq
    rw [← htotal]
    abel
  rw [hrem]
  set ratio : ℝ := (‖P‖ / r) ^ N
  have hratio0 : 0 ≤ ratio := pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  let g : (Fin S.left.count → ℕ) → ℝ :=
    fun m => T.fastRadius ^ (∑ i, m i) * T.majorant m n
  have hg : Summable g := T.columns_summable n
  have hgnn : ∀ m, 0 ≤ g m := fun m =>
    mul_nonneg (pow_nonneg T.fastRadius_positive.le _) (T.majorant_nonnegative m n)
  have hnorm : Summable (fun m : {m // m ∉ s} =>
      ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m‖) :=
    (hsum.summable.norm).subtype _
  have hgsub : Summable (fun m : {m // m ∉ s} => g m) := hg.subtype _
  have hscaled : Summable (fun m : {m // m ∉ s} => ratio * g m) := by
    simpa [smul_eq_mul] using hgsub.const_smul ratio
  have hpoint : ∀ m : {m // m ∉ s},
      ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m‖ ≤ ratio * g m := by
    intro m
    have hcharge : N ≤ ∑ j, S.left.weight j * m.1 j := by
      have hgt : K < sideLeftCharge S m.1 :=
        not_le.mp ((mem_dummyLeftIndices_iff S K m.1).not.mp m.2)
      simpa [sideLeftCharge] using hN.trans (Nat.succ_le_of_lt hgt)
    have hmaj := transformCoeff_le_majorant T upper hq hR hx m.1 n
    have hmon : ‖fastMonomial E m.1‖ ≤ T.fastRadius ^ (∑ i, m.1 i) * ratio := by
      rw [hEdef]
      refine (monomial_high_fast_le (fun j => S.left.weight j) A hr hP hAr m.1 hcharge).trans ?_
      exact mul_le_mul_of_nonneg_right (fastPow_quarter_le T _) hratio0
    rw [norm_mul]
    calc ‖T.transformCoefficient upper q R (Fin.append m.1 n) x‖ * ‖fastMonomial E m.1‖
        ≤ T.majorant m.1 n * (T.fastRadius ^ (∑ i, m.1 i) * ratio) :=
          mul_le_mul hmaj hmon (norm_nonneg _) (T.majorant_nonnegative m.1 n)
      _ = ratio * g m.1 := by
          dsimp [g]
          ring
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  refine (hnorm.tsum_le_tsum hpoint hscaled).trans ?_
  have hfac : ∑' m : {m // m ∉ s}, ratio * g m = ratio * ∑' m : {m // m ∉ s}, g m := by
    simpa [smul_eq_mul] using hgsub.tsum_const_smul ratio
  rw [hfac, mul_comm]
  exact mul_le_mul_of_nonneg_right (Summable.tsum_subtype_le g {m | m ∉ s} hgnn hg) hratio0

private lemma rightTail_norm_le {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (n : Fin S.right.count → ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ < T.fastRadius) :
    ‖T.rightTail true n upper q R x E‖ ≤
      ∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n := by
  have hs := T.right_tail_sum true n upper q R x E hq hR hx hE
  have hsum : HasSum (fun m : Fin S.left.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m)
      (T.rightTail true n upper q R x E) := by
    simpa using hs
  rw [← hsum.tsum_eq]
  have hterm : ∀ m : Fin S.left.count → ℕ,
      ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m‖ ≤
        T.fastRadius ^ (∑ i, m i) * T.majorant m n := by
    intro m
    rw [norm_mul, mul_comm (T.fastRadius ^ _)]
    exact mul_le_mul (transformCoeff_le_majorant T upper hq hR hx m n)
      ((norm_fastMonomial_le E m).trans (pow_le_pow_left₀ (norm_nonneg _) hE.le _))
      (norm_nonneg _) (T.majorant_nonnegative m n)
  exact (norm_tsum_le_tsum_norm hsum.summable.norm).trans
    (Summable.tsum_le_tsum hterm hsum.summable.norm (T.columns_summable n))

private lemma leftTail_norm_le {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (m : Fin S.left.count → ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {H : ComplexSpace S.right.count} (hH : ‖H‖ < T.fastRadius) :
    ‖T.leftTail true m upper q R x H‖ ≤
      ∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n := by
  have hs := T.left_tail_sum true m upper q R x H hq hR hx hH
  have hsum : HasSum (fun n : Fin S.right.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial H n)
      (T.leftTail true m upper q R x H) := by
    simpa using hs
  rw [← hsum.tsum_eq]
  have hterm : ∀ n : Fin S.right.count → ℕ,
      ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial H n‖ ≤
        T.fastRadius ^ (∑ i, n i) * T.majorant m n := by
    intro n
    rw [norm_mul, mul_comm (T.fastRadius ^ _)]
    exact mul_le_mul (transformCoeff_le_majorant T upper hq hR hx m n)
      ((norm_fastMonomial_le H n).trans (pow_le_pow_left₀ (norm_nonneg _) hH.le _))
      (norm_nonneg _) (T.majorant_nonnegative m n)
  exact (norm_tsum_le_tsum_norm hsum.summable.norm).trans
    (Summable.tsum_le_tsum hterm hsum.summable.norm (T.rows_summable m))

private lemma transformFinset_right_norm_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    (s : Finset (Fin S.left.count → ℕ)) (k : Fin S.right.count → ℕ)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ ≤ T.fastRadius) :
    ‖∑ m ∈ s, T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m‖ ≤
      ∑ m ∈ s, T.majorant m k * T.fastRadius ^ (∑ i, m i) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (transformCoeff_le_majorant T upper hq hR hx m k)
    ((norm_fastMonomial_le E m).trans (pow_le_pow_left₀ (norm_nonneg _) hE _))
    (norm_nonneg _) (T.majorant_nonnegative m k)

private lemma transformFinset_left_norm_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    (m : Fin S.left.count → ℕ) (s : Finset (Fin S.right.count → ℕ))
    {H : ComplexSpace S.right.count} (hH : ‖H‖ ≤ T.fastRadius) :
    ‖∑ k ∈ s, T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖ ≤
      ∑ k ∈ s, T.majorant m k * T.fastRadius ^ (∑ i, k i) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (transformCoeff_le_majorant T upper hq hR hx m k)
    ((norm_fastMonomial_le H k).trans (pow_le_pow_left₀ (norm_nonneg _) hH _))
    (norm_nonneg _) (T.majorant_nonnegative m k)

private lemma retainedDrift_budget_sub {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K n : ℕ) (hnK : n ≤ K) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) :
    retainedDrift T K upper q R x E H - retainedDrift T n upper q R x E H =
      ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k +
      ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k := by
  classical
  have hL := dummyLeftIndices_mono S hnK
  have hR := dummyRightIndices_mono S hnK
  simp only [retainedDrift]
  have houter : (∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
      (∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) +
      ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k :=
    (Finset.sum_sdiff hL).symm
  have hinner : ∀ m, (∑ k ∈ dummyRightIndices S K,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
      (∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) +
      ∑ k ∈ dummyRightIndices S n,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k :=
    fun m => (Finset.sum_sdiff hR).symm
  rw [houter]
  have hswap : (∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
      T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) =
      ∑ m ∈ dummyLeftIndices S n,
        ((∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
            T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k) +
          ∑ k ∈ dummyRightIndices S n,
            T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
              fastMonomial H k) := by
    refine Finset.sum_congr rfl fun m _ => hinner m
  rw [hswap, Finset.sum_add_distrib]
  abel

private lemma degree_le_sideLeftCharge (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) :
    (∑ i, m i) ≤ sideLeftCharge S m := by
  unfold sideLeftCharge
  refine Finset.sum_le_sum fun i _ => ?_
  have hw : 1 ≤ S.left.weight i := S.left.positive i
  calc
    m i = 1 * m i := (one_mul _).symm
    _ ≤ S.left.weight i * m i := Nat.mul_le_mul_right _ hw

private lemma degree_le_sideRightCharge (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) :
    (∑ i, n i) ≤ sideRightCharge S n := by
  unfold sideRightCharge
  refine Finset.sum_le_sum fun i _ => ?_
  have hw : 1 ≤ S.right.weight i := S.right.positive i
  calc
    n i = 1 * n i := (one_mul _).symm
    _ ≤ S.right.weight i * n i := Nat.mul_le_mul_right _ hw

private lemma fastMonomial_norm_le_add_one_pow {k : ℕ} (H : ComplexSpace k) (m : Fin k → ℕ)
    {K : ℕ} (hdeg : (∑ i, m i) ≤ K) : ‖fastMonomial H m‖ ≤ (‖H‖ + 1) ^ K := by
  have hbase : 1 ≤ ‖H‖ + 1 := by linarith [norm_nonneg H]
  exact (norm_fastMonomial_le H m).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖H‖ ≤ ‖H‖ + 1) _).trans
      (pow_le_pow_right₀ hbase hdeg))

private lemma sum_le_of_subset_nonneg {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hsub : s ⊆ t) (hf : ∀ i ∈ t, 0 ≤ f i) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
  classical
  have hnn : 0 ≤ ∑ i ∈ t \ s, f i :=
    Finset.sum_nonneg fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  calc
    ∑ i ∈ s, f i = 0 + ∑ i ∈ s, f i := by ring
    _ ≤ (∑ i ∈ t \ s, f i) + ∑ i ∈ s, f i := add_le_add_left hnn _
    _ = ∑ i ∈ t, f i := Finset.sum_sdiff hsub

/-- Dropping right indices of charge above `n` changes the retained transform by at most
`2 * explicitMixedMajorantConst` times `(‖P‖ / r) ^ (n + 1)`, when the right profile is a weight
power of `P`. -/
private lemma retainedTransform_powerRight_sub_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K n : ℕ) (hnK : n ≤ K) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ < T.fastRadius)
    {A : ComplexSpace S.right.count} {P : ℂ} {r : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ r)
    (hAr : ‖fun j => A j * (r : ℂ) ^ S.right.weight j‖ ≤ T.fastRadius / 4)
    {H : ComplexSpace S.right.count}
    (hHdef : H = fun j => A j * P ^ S.right.weight j) (hH : ‖H‖ < T.fastRadius) :
    ‖retainedTransform T K upper q R x E H - retainedTransform T n upper q R x E H‖ ≤
      2 * explicitMixedMajorantConst T K * (‖P‖ / r) ^ (n + 1) := by
  classical
  set ratio : ℝ := (‖P‖ / r) ^ (n + 1)
  have hratio0 : 0 ≤ ratio := pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  have hNK : n + 1 ≤ K + 1 := Nat.succ_le_succ hnK
  set M : ℝ := explicitMixedMajorantConst T K
  have hpieces := explicitMixedMajorant_pieces_le T K
  rw [retainedTransform_budget_sub T K n hnK upper q R x E H]
  refine (norm_add_le _ _).trans ?_
  have hfast0 : 0 ≤ T.fastRadius := T.fastRadius_positive.le
  have hleft : ‖∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
      (T.leftTail true m upper q R x H -
        ∑ k ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
        fastMonomial E m‖ ≤ M * ratio := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        ‖(T.leftTail true m upper q R x H -
            ∑ k ∈ dummyRightIndices S K,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
          fastMonomial E m‖ ≤
          ((∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) *
            T.fastRadius ^ (∑ i, m i)) * ratio := by
      intro m _
      rw [norm_mul]
      have hbr := leftTail_sub_high_le T m K (n + 1) hNK upper hq hR hx hr hP hAr hHdef hH
      have hEm : ‖fastMonomial E m‖ ≤ T.fastRadius ^ (∑ i, m i) :=
        (norm_fastMonomial_le E m).trans (pow_le_pow_left₀ (norm_nonneg _) hE.le _)
      have hrow0 : 0 ≤ (∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) * ratio :=
        mul_nonneg (tsum_nonneg fun t =>
          mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m t)) hratio0
      calc ‖T.leftTail true m upper q R x H -
            ∑ k ∈ dummyRightIndices S K,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖ *
            ‖fastMonomial E m‖
          ≤ ((∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) * ratio) *
              (T.fastRadius ^ (∑ i, m i)) :=
            mul_le_mul hbr hEm (norm_nonneg _) hrow0
        _ = ((∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) *
              T.fastRadius ^ (∑ i, m i)) * ratio := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hratio0
    refine (sum_le_of_subset_nonneg (Finset.sdiff_subset) fun m _ => ?_).trans hpieces.1
    exact mul_nonneg (tsum_nonneg fun t =>
      mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m t)) (pow_nonneg hfast0 _)
  have hright : ‖∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
      (T.rightTail true k upper q R x E -
        ∑ m ∈ dummyLeftIndices S n,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
        fastMonomial H k‖ ≤ M * ratio := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        ‖(T.rightTail true k upper q R x E -
            ∑ m ∈ dummyLeftIndices S n,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
          fastMonomial H k‖ ≤
          ratio * ((∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) *
              T.fastRadius ^ (∑ i, k i) +
            (∑ m ∈ dummyLeftIndices S n,
              T.majorant m k * T.fastRadius ^ (∑ i, m i)) * T.fastRadius ^ (∑ i, k i)) := by
      intro k hk
      have hgt : n < sideRightCharge S k :=
        not_le.mp ((mem_dummyRightIndices_iff S n k).not.mp (Finset.mem_sdiff.mp hk).2)
      have hcharge : n + 1 ≤ ∑ j, S.right.weight j * k j := by
        simpa [sideRightCharge] using Nat.succ_le_of_lt hgt
      have hHk : ‖fastMonomial H k‖ ≤ T.fastRadius ^ (∑ i, k i) * ratio := by
        rw [hHdef]
        refine (monomial_high_fast_le (fun j => S.right.weight j) A hr hP hAr k hcharge).trans ?_
        exact mul_le_mul_of_nonneg_right (fastPow_quarter_le T _) hratio0
      have hbr : ‖T.rightTail true k upper q R x E -
          ∑ m ∈ dummyLeftIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m‖ ≤
          (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) +
            ∑ m ∈ dummyLeftIndices S n,
              T.majorant m k * T.fastRadius ^ (∑ i, m i) := by
        calc ‖T.rightTail true k upper q R x E -
              ∑ m ∈ dummyLeftIndices S n,
                T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m‖
            ≤ ‖T.rightTail true k upper q R x E‖ +
                ‖∑ m ∈ dummyLeftIndices S n,
                  T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m‖ :=
              norm_sub_le _ _
          _ ≤ (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) +
                ∑ m ∈ dummyLeftIndices S n,
                  T.majorant m k * T.fastRadius ^ (∑ i, m i) :=
              add_le_add (rightTail_norm_le T k upper hq hR hx hE)
                (transformFinset_right_norm_le T upper hq hR hx _ k hE.le)
      have hbr0 : 0 ≤ (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) +
          ∑ m ∈ dummyLeftIndices S n, T.majorant m k * T.fastRadius ^ (∑ i, m i) :=
        add_nonneg (tsum_nonneg fun m =>
          mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m k))
          (Finset.sum_nonneg fun m _ =>
            mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg hfast0 _))
      rw [norm_mul]
      calc ‖T.rightTail true k upper q R x E -
            ∑ m ∈ dummyLeftIndices S n,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m‖ *
            ‖fastMonomial H k‖
          ≤ ((∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) +
                ∑ m ∈ dummyLeftIndices S n,
                  T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
              (T.fastRadius ^ (∑ i, k i) * ratio) :=
            mul_le_mul hbr hHk (norm_nonneg _) hbr0
        _ = ratio * (((∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) +
                ∑ m ∈ dummyLeftIndices S n,
                  T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
              T.fastRadius ^ (∑ i, k i)) := by ring
        _ = ratio * ((∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) *
              T.fastRadius ^ (∑ i, k i) +
            (∑ m ∈ dummyLeftIndices S n,
              T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
              T.fastRadius ^ (∑ i, k i)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, mul_comm ratio]
    refine mul_le_mul_of_nonneg_right ?_ hratio0
    rw [Finset.sum_add_distrib]
    have hcol : ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) * T.fastRadius ^ (∑ i, k i) ≤
        ∑ n ∈ dummyRightIndices S K,
          (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) := by
      refine sum_le_of_subset_nonneg Finset.sdiff_subset fun k _ => ?_
      exact mul_nonneg (tsum_nonneg fun m =>
        mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m k)) (pow_nonneg hfast0 _)
    have hrect : ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        (∑ m ∈ dummyLeftIndices S n, T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
          T.fastRadius ^ (∑ i, k i) ≤
        ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) := by
      have hswap : ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
          (∑ m ∈ dummyLeftIndices S n, T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
            T.fastRadius ^ (∑ i, k i) =
          ∑ m ∈ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
            T.majorant m k * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, k i) := by
        refine Eq.trans ?_ Finset.sum_comm
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_mul _ _ _
      rw [hswap]
      refine (sum_le_of_subset_nonneg (dummyLeftIndices_mono S hnK) fun m _ => ?_).trans ?_
      · exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg hfast0 _))
            (pow_nonneg hfast0 _)
      exact Finset.sum_le_sum fun m _ =>
        sum_le_of_subset_nonneg Finset.sdiff_subset fun k _ =>
          mul_nonneg (mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg hfast0 _))
            (pow_nonneg hfast0 _)
    have hpiece2 : 0 ≤ ∑ n ∈ dummyRightIndices S K,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (tsum_nonneg fun m =>
        mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m n)) (pow_nonneg hfast0 _)
    have hpiece1 : 0 ≤ ∑ m ∈ dummyLeftIndices S K,
        (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) :=
      Finset.sum_nonneg fun m _ => mul_nonneg (tsum_nonneg fun n =>
        mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m n)) (pow_nonneg hfast0 _)
    have hsum : (∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
          (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) * T.fastRadius ^ (∑ i, k i)) +
        ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
          (∑ m ∈ dummyLeftIndices S n, T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
            T.fastRadius ^ (∑ i, k i) ≤ M := by
      have h23 : (∑ n ∈ dummyRightIndices S K,
            (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
          ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
            T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) ≤ M := by
        change _ ≤ explicitMixedMajorantConst T K
        unfold explicitMixedMajorantConst
        linarith [T.stateRadius_positive, hpiece1]
      exact (add_le_add hcol hrect).trans h23
    exact hsum
  calc ‖∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        (T.leftTail true m upper q R x H -
          ∑ k ∈ dummyRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
          fastMonomial E m‖ +
      ‖∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        (T.rightTail true k upper q R x E -
          ∑ m ∈ dummyLeftIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
          fastMonomial H k‖
      ≤ M * ratio + M * ratio := add_le_add hleft hright
    _ = 2 * M * ratio := by ring

/-- Dropping left indices of charge above `n` changes the retained transform by at most
`2 * explicitMixedMajorantConst` times `(‖P‖ / r) ^ (n + 1)`, when the left profile is a weight
power of `P`. -/
private lemma retainedTransform_powerLeft_sub_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K n : ℕ) (hnK : n ≤ K) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {H : ComplexSpace S.right.count} (hH : ‖H‖ < T.fastRadius)
    {A : ComplexSpace S.left.count} {P : ℂ} {r : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ r)
    (hAr : ‖fun j => A j * (r : ℂ) ^ S.left.weight j‖ ≤ T.fastRadius / 4)
    {E : ComplexSpace S.left.count}
    (hEdef : E = fun j => A j * P ^ S.left.weight j) (hE : ‖E‖ < T.fastRadius) :
    ‖retainedTransform T K upper q R x E H - retainedTransform T n upper q R x E H‖ ≤
      2 * explicitMixedMajorantConst T K * (‖P‖ / r) ^ (n + 1) := by
  classical
  set ratio : ℝ := (‖P‖ / r) ^ (n + 1)
  have hratio0 : 0 ≤ ratio := pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  set M : ℝ := explicitMixedMajorantConst T K
  have hpieces := explicitMixedMajorant_pieces_le T K
  rw [retainedTransform_budget_sub T K n hnK upper q R x E H]
  refine (norm_add_le _ _).trans ?_
  have hfast0 : 0 ≤ T.fastRadius := T.fastRadius_positive.le
  have hleft : ‖∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
      (T.leftTail true m upper q R x H -
        ∑ k ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
        fastMonomial E m‖ ≤ M * ratio := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        ‖(T.leftTail true m upper q R x H -
            ∑ k ∈ dummyRightIndices S K,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
          fastMonomial E m‖ ≤
          ratio * ((∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) *
              T.fastRadius ^ (∑ i, m i) +
            (∑ k ∈ dummyRightIndices S K,
              T.majorant m k * T.fastRadius ^ (∑ i, k i)) *
              T.fastRadius ^ (∑ i, m i)) := by
      intro m hm
      have hgt : n < sideLeftCharge S m :=
        not_le.mp ((mem_dummyLeftIndices_iff S n m).not.mp (Finset.mem_sdiff.mp hm).2)
      have hcharge : n + 1 ≤ ∑ j, S.left.weight j * m j := by
        simpa [sideLeftCharge] using Nat.succ_le_of_lt hgt
      have hEm : ‖fastMonomial E m‖ ≤ T.fastRadius ^ (∑ i, m i) * ratio := by
        rw [hEdef]
        refine (monomial_high_fast_le (fun j => S.left.weight j) A hr hP hAr m hcharge).trans ?_
        exact mul_le_mul_of_nonneg_right (fastPow_quarter_le T _) hratio0
      have hbr : ‖T.leftTail true m upper q R x H -
          ∑ k ∈ dummyRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖ ≤
          (∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) +
            ∑ k ∈ dummyRightIndices S K,
              T.majorant m k * T.fastRadius ^ (∑ i, k i) := by
        calc ‖T.leftTail true m upper q R x H -
              ∑ k ∈ dummyRightIndices S K,
                T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖
            ≤ ‖T.leftTail true m upper q R x H‖ +
                ‖∑ k ∈ dummyRightIndices S K,
                  T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖ :=
              norm_sub_le _ _
          _ ≤ (∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) +
                ∑ k ∈ dummyRightIndices S K,
                  T.majorant m k * T.fastRadius ^ (∑ i, k i) :=
              add_le_add (leftTail_norm_le T m upper hq hR hx hH)
                (transformFinset_left_norm_le T upper hq hR hx m _ hH.le)
      have hbr0 : 0 ≤ (∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) +
          ∑ k ∈ dummyRightIndices S K, T.majorant m k * T.fastRadius ^ (∑ i, k i) :=
        add_nonneg (tsum_nonneg fun t =>
          mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m t))
          (Finset.sum_nonneg fun k _ =>
            mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg hfast0 _))
      rw [norm_mul]
      calc ‖T.leftTail true m upper q R x H -
            ∑ k ∈ dummyRightIndices S K,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k‖ *
            ‖fastMonomial E m‖
          ≤ ((∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) +
                ∑ k ∈ dummyRightIndices S K,
                  T.majorant m k * T.fastRadius ^ (∑ i, k i)) *
              (T.fastRadius ^ (∑ i, m i) * ratio) :=
            mul_le_mul hbr hEm (norm_nonneg _) hbr0
        _ = ratio * (((∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) +
                ∑ k ∈ dummyRightIndices S K,
                  T.majorant m k * T.fastRadius ^ (∑ i, k i)) *
              T.fastRadius ^ (∑ i, m i)) := by ring
        _ = ratio * ((∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) *
              T.fastRadius ^ (∑ i, m i) +
            (∑ k ∈ dummyRightIndices S K,
              T.majorant m k * T.fastRadius ^ (∑ i, k i)) *
              T.fastRadius ^ (∑ i, m i)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, mul_comm ratio]
    refine mul_le_mul_of_nonneg_right ?_ hratio0
    rw [Finset.sum_add_distrib]
    have hrow : ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        (∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) * T.fastRadius ^ (∑ i, m i) ≤
        ∑ m ∈ dummyLeftIndices S K,
          (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) := by
      refine sum_le_of_subset_nonneg Finset.sdiff_subset fun m _ => ?_
      exact mul_nonneg (tsum_nonneg fun t =>
        mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m t)) (pow_nonneg hfast0 _)
    have hrect : ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        (∑ k ∈ dummyRightIndices S K, T.majorant m k * T.fastRadius ^ (∑ i, k i)) *
          T.fastRadius ^ (∑ i, m i) ≤
        ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) := by
      have hswap : ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
          (∑ k ∈ dummyRightIndices S K, T.majorant m k * T.fastRadius ^ (∑ i, k i)) *
            T.fastRadius ^ (∑ i, m i) =
          ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
            T.majorant m k * T.fastRadius ^ (∑ i, k i) * T.fastRadius ^ (∑ i, m i) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        exact Finset.sum_mul _ _ _
      rw [hswap]
      have hord : ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
          T.majorant m k * T.fastRadius ^ (∑ i, k i) * T.fastRadius ^ (∑ i, m i) =
          ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n, ∑ k ∈ dummyRightIndices S K,
            T.majorant m k * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, k i) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hord]
      exact sum_le_of_subset_nonneg Finset.sdiff_subset fun m _ =>
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg hfast0 _))
            (pow_nonneg hfast0 _)
    have hpiece3 : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
        T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
        mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg hfast0 _))
          (pow_nonneg hfast0 _)
    have hpiece2 : 0 ≤ ∑ n ∈ dummyRightIndices S K,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (tsum_nonneg fun m =>
        mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m n)) (pow_nonneg hfast0 _)
    have hsum : (∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
          (∑' t, T.fastRadius ^ (∑ i, t i) * T.majorant m t) * T.fastRadius ^ (∑ i, m i)) +
        ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
          (∑ k ∈ dummyRightIndices S K, T.majorant m k * T.fastRadius ^ (∑ i, k i)) *
            T.fastRadius ^ (∑ i, m i) ≤ M := by
      have h13 : (∑ m ∈ dummyLeftIndices S K,
            (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
          ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
            T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) ≤ M := by
        change _ ≤ explicitMixedMajorantConst T K
        unfold explicitMixedMajorantConst
        linarith [T.stateRadius_positive, hpiece2]
      exact (add_le_add hrow hrect).trans h13
    exact hsum
  have hright : ‖∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
      (T.rightTail true k upper q R x E -
        ∑ m ∈ dummyLeftIndices S n,
          T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
        fastMonomial H k‖ ≤ M * ratio := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        ‖(T.rightTail true k upper q R x E -
            ∑ m ∈ dummyLeftIndices S n,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
          fastMonomial H k‖ ≤
          ((∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) *
            T.fastRadius ^ (∑ i, k i)) * ratio := by
      intro k _
      rw [norm_mul]
      have hbr := rightTail_sub_high_le T k n (n + 1) le_rfl upper hq hR hx hr hP hAr hEdef hE
      have hHk : ‖fastMonomial H k‖ ≤ T.fastRadius ^ (∑ i, k i) :=
        (norm_fastMonomial_le H k).trans (pow_le_pow_left₀ (norm_nonneg _) hH.le _)
      have hcol0 : 0 ≤ (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) * ratio :=
        mul_nonneg (tsum_nonneg fun m =>
          mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m k)) hratio0
      calc ‖T.rightTail true k upper q R x E -
            ∑ m ∈ dummyLeftIndices S n,
              T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m‖ *
            ‖fastMonomial H k‖
          ≤ ((∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) * ratio) *
              (T.fastRadius ^ (∑ i, k i)) :=
            mul_le_mul hbr hHk (norm_nonneg _) hcol0
        _ = ((∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m k) *
              T.fastRadius ^ (∑ i, k i)) * ratio := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hratio0
    refine (sum_le_of_subset_nonneg (Finset.sdiff_subset) fun k _ => ?_).trans hpieces.2.1
    exact mul_nonneg (tsum_nonneg fun m =>
      mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m k)) (pow_nonneg hfast0 _)
  calc ‖∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        (T.leftTail true m upper q R x H -
          ∑ k ∈ dummyRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial H k) *
          fastMonomial E m‖ +
      ‖∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        (T.rightTail true k upper q R x E -
          ∑ m ∈ dummyLeftIndices S n,
            T.transformCoefficient upper q R (Fin.append m k) x * fastMonomial E m) *
          fastMonomial H k‖
      ≤ M * ratio + M * ratio := add_le_add hleft hright
    _ = 2 * M * ratio := by ring

/-- A nonzero drift coefficient is charge-balanced, so the only surviving budget gap is the left
complement, and that complement carries `(‖P‖ / r) ^ (n + 1)` when the left profile is a weight
power of `P`. -/
private lemma retainedDrift_powerLeft_sub_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K n : ℕ) (hnK : n ≤ K) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {A : ComplexSpace S.left.count} {P : ℂ} {r : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ r)
    (hAr : ‖fun j => A j * (r : ℂ) ^ S.left.weight j‖ ≤ T.fastRadius / 4)
    {E : ComplexSpace S.left.count}
    (hEdef : E = fun j => A j * P ^ S.left.weight j) (H : ComplexSpace S.right.count) :
    ‖retainedDrift T K upper q R x E H - retainedDrift T n upper q R x E H‖ ≤
      (‖H‖ + 1) ^ K *
        (∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
          T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
        (‖P‖ / r) ^ (n + 1) := by
  classical
  set ratio : ℝ := (‖P‖ / r) ^ (n + 1)
  have hratio0 : 0 ≤ ratio := pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  have hfast0 : 0 ≤ T.fastRadius := T.fastRadius_positive.le
  rw [retainedDrift_budget_sub T K n hnK upper q R x E H]
  have hsecond : ∑ m ∈ dummyLeftIndices S n,
      ∑ k ∈ dummyRightIndices S K \ dummyRightIndices S n,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
          fastMonomial H k = 0 := by
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
    have hLle : sideLeftCharge S m ≤ n := (mem_dummyLeftIndices_iff S n m).1 hm
    have hRgt : n < sideRightCharge S k :=
      not_le.mp ((mem_dummyRightIndices_iff S n k).not.mp (Finset.mem_sdiff.mp hk).2)
    have hne : sideLeftCharge S m ≠ sideRightCharge S k := ne_of_lt (lt_of_le_of_lt hLle hRgt)
    have hzero : T.driftCoefficient upper q R (Fin.append m k) x = 0 := by
      by_contra hz
      have hbal := T.drift_positive_balanced_charge upper q R (Fin.append m k) x hz
      rw [sideLeftCharge_append, sideRightCharge_append] at hbal
      exact hne hbal.2
    rw [hzero]
    ring
  rw [hsecond, add_zero]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
      ‖∑ k ∈ dummyRightIndices S K,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
          fastMonomial H k‖ ≤
        ratio * (∑ k ∈ dummyRightIndices S K,
          T.majorant m k * T.fastRadius ^ (∑ i, m i)) * (‖H‖ + 1) ^ K := by
    intro m hm
    refine (norm_sum_le _ _).trans ?_
    have hgt : n < sideLeftCharge S m :=
      not_le.mp ((mem_dummyLeftIndices_iff S n m).not.mp (Finset.mem_sdiff.mp hm).2)
    have hcharge : n + 1 ≤ ∑ j, S.left.weight j * m j := by
      simpa [sideLeftCharge] using Nat.succ_le_of_lt hgt
    have hEm : ‖fastMonomial E m‖ ≤ T.fastRadius ^ (∑ i, m i) * ratio := by
      rw [hEdef]
      refine (monomial_high_fast_le (fun j => S.left.weight j) A hr hP hAr m hcharge).trans ?_
      exact mul_le_mul_of_nonneg_right (fastPow_quarter_le T _) hratio0
    have hinner : ∀ k ∈ dummyRightIndices S K,
        ‖T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m *
          fastMonomial H k‖ ≤
          ratio * (T.majorant m k * T.fastRadius ^ (∑ i, m i)) * (‖H‖ + 1) ^ K := by
      intro k hk
      have hHk : ‖fastMonomial H k‖ ≤ (‖H‖ + 1) ^ K := by
        refine fastMonomial_norm_le_add_one_pow H k ?_
        exact (degree_le_sideRightCharge S k).trans ((mem_dummyRightIndices_iff S K k).1 hk)
      rw [norm_mul, norm_mul]
      have hmaj := driftCoeff_le_majorant T upper hq hR hx m k
      have hprod0 : 0 ≤ T.majorant m k * (T.fastRadius ^ (∑ i, m i) * ratio) :=
        mul_nonneg (T.majorant_nonnegative m k)
          (mul_nonneg (pow_nonneg hfast0 _) hratio0)
      calc ‖T.driftCoefficient upper q R (Fin.append m k) x‖ * ‖fastMonomial E m‖ *
            ‖fastMonomial H k‖
          ≤ (T.majorant m k * (T.fastRadius ^ (∑ i, m i) * ratio)) * (‖H‖ + 1) ^ K := by
            exact mul_le_mul (mul_le_mul hmaj hEm (norm_nonneg _) (T.majorant_nonnegative m k))
              hHk (norm_nonneg _) hprod0
        _ = ratio * (T.majorant m k * T.fastRadius ^ (∑ i, m i)) * (‖H‖ + 1) ^ K := by ring
    refine (Finset.sum_le_sum hinner).trans ?_
    have hpull : ∑ k ∈ dummyRightIndices S K,
        ratio * (T.majorant m k * T.fastRadius ^ (∑ i, m i)) * (‖H‖ + 1) ^ K =
        (∑ k ∈ dummyRightIndices S K,
          ratio * (T.majorant m k * T.fastRadius ^ (∑ i, m i))) * (‖H‖ + 1) ^ K :=
      (Finset.sum_mul _ _ _).symm
    rw [hpull]
    have hconst : ∑ k ∈ dummyRightIndices S K,
        ratio * (T.majorant m k * T.fastRadius ^ (∑ i, m i)) =
        ratio * ∑ k ∈ dummyRightIndices S K,
          T.majorant m k * T.fastRadius ^ (∑ i, m i) :=
      (Finset.mul_sum _ _ _).symm
    rw [hconst]
  refine (Finset.sum_le_sum hterm).trans ?_
  have hpull : ∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
      ratio * (∑ k ∈ dummyRightIndices S K,
        T.majorant m k * T.fastRadius ^ (∑ i, m i)) * (‖H‖ + 1) ^ K =
      (∑ m ∈ dummyLeftIndices S K \ dummyLeftIndices S n,
        ∑ k ∈ dummyRightIndices S K,
          T.majorant m k * T.fastRadius ^ (∑ i, m i)) *
        (ratio * (‖H‖ + 1) ^ K) := by
    refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hpull]
  have hreorder : (‖H‖ + 1) ^ K *
      (∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
        T.majorant m k * T.fastRadius ^ (∑ i, m i)) * ratio =
      (∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
        T.majorant m k * T.fastRadius ^ (∑ i, m i)) * (ratio * (‖H‖ + 1) ^ K) := by
    ring
  rw [hreorder]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hratio0 (pow_nonneg (by linarith [norm_nonneg H]) _))
  refine (sum_le_of_subset_nonneg (Finset.sdiff_subset) fun m _ => ?_).trans le_rfl
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg hfast0 _)

private lemma integral_eq_sub_Icc_complex {f f' : ℝ → ℂ}
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..τ, f' s = f τ - f 0 := by
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun s hs => (hf s hs).continuousWithinAt
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
    (hf_cont.mono hsub) (fun s hs => ?_)
    ((hf'.mono hsub).intervalIntegrable_of_Icc hτ.1)
  have hs1 : s < 1 := lt_of_lt_of_le hs.2 hτ.2
  exact (hf s ⟨hs.1.le, hs1.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs1)

private lemma hasDerivWithinAt_integral_Icc_real {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun τ : ℝ => ∫ s in (0 : ℝ)..τ, f s) (f t) (Icc (0 : ℝ) 1) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont : ContinuousWithinAt f (Icc (0 : ℝ) 1) t := hf t ht
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ))
    self_mem_nhdsWithin] with τ ⟨hτ_ball, hτ⟩
  have hτ_dist : |τ - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
  have hint1 : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hf.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)).intervalIntegrable
  have hint2 : IntervalIntegrable f MeasureTheory.volume t τ :=
    (hf.mono (uIcc_subset_Icc ht hτ)).intervalIntegrable
  have hconst : IntervalIntegrable (fun _ : ℝ => f t) MeasureTheory.volume t τ :=
    intervalIntegrable_const
  have hsplit : (∫ s in (0 : ℝ)..τ, f s) - (∫ s in (0 : ℝ)..t, f s) - (τ - t) • f t =
      ∫ s in t..τ, (f s - f t) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hc : ∫ s in t..τ, f t = (τ - t) • f t := intervalIntegral.integral_const (f t)
    rw [intervalIntegral.integral_sub hint2 hconst, hc, ← hadd]
    abel
  rw [hsplit]
  have hbd : ∀ s ∈ Set.uIoc t τ, ‖f s - f t‖ ≤ ε := by
    intro s hs
    have hs_uIcc : s ∈ Set.uIcc t τ := Set.uIoc_subset_uIcc hs
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hτ hs_uIcc
    have hs_dist : dist s t < δ := by
      rw [Real.dist_eq]
      rcases Set.mem_uIcc.mp hs_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : |s - t| ≤ |τ - t| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        exact lt_of_le_of_lt this hτ_dist
      · have : |s - t| ≤ |τ - t| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact lt_of_le_of_lt this hτ_dist
    exact le_of_lt (by simpa [dist_eq_norm] using hclose hs_Icc hs_dist)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa only [Real.norm_eq_abs, mul_comm ε] using hint_norm

private lemma integral_eq_sub_Icc_real {f f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..τ, f' s = f τ - f 0 := by
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun s hs => (hf s hs).continuousWithinAt
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
    (hf_cont.mono hsub) (fun s hs => ?_)
    ((hf'.mono hsub).intervalIntegrable_of_Icc hτ.1)
  have hs1 : s < 1 := lt_of_lt_of_le hs.2 hτ.2
  exact (hf s ⟨hs.1.le, hs1.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs1)

/-- Integrating factor on `[0, 1]`: if `‖δ'‖ ≤ A ‖δ‖ + B` with `A, B ≥ 0`, then
`‖δ τ‖ ≤ (‖δ 0‖ + B) * exp A`. -/
private lemma norm_le_exp_mul_of_deriv_le {δ : ℝ → ℂ} {δ' : ℝ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ'c : ContinuousOn δ' (Icc (0 : ℝ) 1))
    (hδ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt δ (δ' s) (Icc (0 : ℝ) 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖δ' s‖ ≤ A * ‖δ s‖ + B) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ‖δ τ‖ ≤ (‖δ 0‖ + B) * Real.exp A := by
  let g : ℝ → ℝ := fun s => A * ‖δ s‖ + B
  have hδc : ContinuousOn δ (Icc (0 : ℝ) 1) := fun s hs => (hδ s hs).continuousWithinAt
  have hgcont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    refine (continuousOn_const.mul (continuous_norm.comp_continuousOn hδc)).add continuousOn_const
  let Ψ : ℝ → ℝ := fun τ => ‖δ 0‖ + ∫ s in (0 : ℝ)..τ, g s
  have hΨ_ge : ∀ τ ∈ Icc (0 : ℝ) 1, ‖δ τ‖ ≤ Ψ τ := by
    intro τ hτ
    have hsubI : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
    have heq_int := integral_eq_sub_Icc_complex hδ'c hδ hτ
    have hδeq : δ τ = δ 0 + ∫ s in (0 : ℝ)..τ, δ' s := by
      rw [heq_int]
      abel
    have hnorm_int : ‖∫ s in (0 : ℝ)..τ, δ' s‖ ≤ ∫ s in (0 : ℝ)..τ, ‖δ' s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hτ.1
    have hmono : ∫ s in (0 : ℝ)..τ, ‖δ' s‖ ≤ ∫ s in (0 : ℝ)..τ, g s :=
      intervalIntegral.integral_mono_on hτ.1
        ((continuous_norm.comp_continuousOn (hδ'c.mono hsubI)).intervalIntegrable_of_Icc hτ.1)
        ((hgcont.mono hsubI).intervalIntegrable_of_Icc hτ.1)
        (fun s hs => hbd s ⟨hs.1, hs.2.trans hτ.2⟩)
    have hsum : ‖δ 0‖ + ‖∫ s in (0 : ℝ)..τ, δ' s‖ ≤ Ψ τ := by
      unfold Ψ
      exact add_le_add_right (hnorm_int.trans hmono) _
    calc ‖δ τ‖ = ‖δ 0 + ∫ s in (0 : ℝ)..τ, δ' s‖ := by rw [hδeq]
      _ ≤ ‖δ 0‖ + ‖∫ s in (0 : ℝ)..τ, δ' s‖ := norm_add_le _ _
      _ ≤ Ψ τ := hsum
  have hΨ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (g s) (Icc (0 : ℝ) 1) s := by
    intro s hs
    simpa [Ψ, g] using (hasDerivWithinAt_integral_Icc_real hgcont hs).const_add ‖δ 0‖
  let F' : ℝ → ℝ := fun s => Real.exp (-A * s) * (g s - A * Ψ s)
  let F : ℝ → ℝ := fun s => Real.exp (-A * s) * Ψ s
  have hF'_cont : ContinuousOn F' (Icc (0 : ℝ) 1) := by
    have hΨc : ContinuousOn Ψ (Icc (0 : ℝ) 1) := fun s hs => (hΨ_deriv s hs).continuousWithinAt
    have hexp : ContinuousOn (fun s : ℝ => Real.exp (-A * s)) (Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hexp.mul (hgcont.sub (continuousOn_const.mul hΨc))
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' s) (Icc (0 : ℝ) 1) s := by
    intro s hs
    have hlin : HasDerivAt (fun t : ℝ => -A * t) (-A) s := by
      simpa using (hasDerivAt_id s).const_mul (-A)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-A * t)) (Real.exp (-A * s) * -A) s :=
      (Real.hasDerivAt_exp (-A * s)).comp s hlin
    have hmul := (hexp.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).mul (hΨ_deriv s hs)
    have hfun : ((fun t : ℝ => Real.exp (-A * t)) * Ψ) = F := by
      ext t
      rfl
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    unfold F'
    ring
  intro τ hτ
  have hF_eq := integral_eq_sub_Icc_real hF'_cont hF_deriv hτ
  have hF'le : ∀ s ∈ Icc (0 : ℝ) τ, F' s ≤ B := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ.2⟩
    have hdiff : ‖δ s‖ - Ψ s ≤ 0 := by linarith [hΨ_ge s hs1]
    have hsub : g s - A * Ψ s ≤ B := by
      unfold g
      have hAneg : A * (‖δ s‖ - Ψ s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA hdiff
      linarith
    have hexp_le : Real.exp (-A * s) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hA, hs.1])
    have hexp_pos : 0 ≤ Real.exp (-A * s) := (Real.exp_pos _).le
    calc F' s = Real.exp (-A * s) * (g s - A * Ψ s) := rfl
      _ ≤ Real.exp (-A * s) * B := mul_le_mul_of_nonneg_left hsub hexp_pos
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hexp_le hB
      _ = B := one_mul _
  have hsubI : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
  have hint_le : ∫ s in (0 : ℝ)..τ, F' s ≤ ∫ s in (0 : ℝ)..τ, B :=
    intervalIntegral.integral_mono_on hτ.1
      ((hF'_cont.mono hsubI).intervalIntegrable_of_Icc hτ.1)
      (continuousOn_const.intervalIntegrable_of_Icc hτ.1)
      hF'le
  have hint_const : ∫ s in (0 : ℝ)..τ, B = τ * B := by
    simp [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hF0 : F 0 = ‖δ 0‖ := by
    unfold F Ψ
    simp [Real.exp_zero]
  have hFτ : F τ ≤ ‖δ 0‖ + B := by
    have hinc : F τ - F 0 ≤ τ * B := by
      rw [hF_eq, hint_const] at hint_le
      exact hint_le
    have hτB : τ * B ≤ B := by nlinarith [hτ.2, hB]
    linarith [hF0]
  have hΨ_eq : Ψ τ = Real.exp (A * τ) * F τ := by
    unfold F
    rw [← mul_assoc, ← Real.exp_add]
    have hsum : A * τ + -A * τ = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  have hexpA : Real.exp (A * τ) ≤ Real.exp A :=
    Real.exp_le_exp.mpr (by nlinarith [hA, hτ.1, hτ.2])
  calc ‖δ τ‖ ≤ Ψ τ := hΨ_ge τ hτ
    _ = Real.exp (A * τ) * F τ := hΨ_eq
    _ ≤ Real.exp A * (‖δ 0‖ + B) := by
        by_cases hF0 : 0 ≤ F τ
        · exact mul_le_mul hexpA hFτ hF0 (Real.exp_pos _).le
        · have hneg : Real.exp (A * τ) * F τ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_ge hF0)
          have hnn : 0 ≤ Real.exp A * (‖δ 0‖ + B) :=
            mul_nonneg (Real.exp_pos _).le (by linarith [norm_nonneg (δ 0), hB])
          exact hneg.trans hnn
    _ = (‖δ 0‖ + B) * Real.exp A := by ring

/-- A function analytic on a state disk and bounded on the closed three-quarter disk is Lipschitz
on the closed half disk, with constant `4 * max B 0 / R`. -/
private lemma lipschitz_of_analytic_bound {f : ℂ → ℂ} {c : ℂ} {R B : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hB : ∀ z ∈ Metric.closedBall c (3 * R / 4), ‖f z‖ ≤ B) :
    ∀ u v : ℂ, ‖u - c‖ ≤ R / 2 → ‖v - c‖ ≤ R / 2 →
      ‖f u - f v‖ ≤ (4 * max B 0 / R) * ‖u - v‖ := by
  let B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hBall : ∀ z ∈ Metric.closedBall c (3 * R / 4), ‖f z‖ ≤ B' :=
    fun z hz => (hB z hz).trans (le_max_left _ _)
  intro u v hu hv
  have hr4 : 0 < R / 4 := div_pos hR (by norm_num)
  have hderiv : ∀ z ∈ Metric.closedBall c (R / 2), ‖deriv f z‖ ≤ 4 * B' / R := by
    intro z hz
    have hz' : dist z c ≤ R / 2 := by simpa [Metric.mem_closedBall] using hz
    have hsub : closure (Metric.ball z (R / 4)) ⊆ Metric.ball c R := by
      rw [closure_ball _ hr4.ne']
      intro w hw
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      calc dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
        _ ≤ R / 4 + R / 2 := add_le_add hw hz'
        _ < R := by linarith
    have hsubB : closure (Metric.ball z (R / 4)) ⊆ Metric.closedBall c (3 * R / 4) := by
      rw [closure_ball _ hr4.ne']
      intro w hw
      rw [Metric.mem_closedBall] at hw ⊢
      calc dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
        _ ≤ R / 4 + R / 2 := add_le_add hw hz'
        _ = 3 * R / 4 := by ring
    have hdiff : DifferentiableOn ℂ f (Metric.ball c R) :=
      fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
    have hd : DiffContOnCl ℂ f (Metric.ball z (R / 4)) := (hdiff.mono hsub).diffContOnCl
    have hC : ∀ w ∈ Metric.sphere z (R / 4), ‖f w‖ ≤ B' := by
      intro w hw
      apply hBall w
      apply hsubB
      rw [closure_ball _ hr4.ne']
      exact Metric.sphere_subset_closedBall hw
    have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 hd hC
    have heq : B' / (R / 4) = 4 * B' / R := by field_simp
    rw [heq] at hest
    exact hest
  have hdiffClosed : ∀ z ∈ Metric.closedBall c (R / 2), DifferentiableAt ℂ f z := by
    intro z hz
    have hzball : z ∈ Metric.ball c R := by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hz (by linarith)
    exact (hf z hzball).differentiableAt
  have hu_mem : u ∈ Metric.closedBall c (R / 2) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hv_mem : v ∈ Metric.closedBall c (R / 2) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
  have hlip :=
    (convex_closedBall c (R / 2)).norm_image_sub_le_of_norm_deriv_le hdiffClosed hderiv hv_mem hu_mem
  simpa [B', dist_eq_norm, norm_sub_rev] using hlip

private lemma retainedTransform_norm_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ < T.fastRadius)
    {H : ComplexSpace S.right.count} (hH : ‖H‖ < T.fastRadius) :
    ‖retainedTransform T K upper q R x E H‖ ≤ explicitMixedMajorantConst T K := by
  have hEfast : ‖E‖ ≤ T.fastRadius := hE.le
  have hHfast : ‖H‖ ≤ T.fastRadius := hH.le
  have hfast0 : 0 ≤ T.fastRadius := T.fastRadius_positive.le
  unfold retainedTransform
  have hleft : ‖∑ m ∈ dummyLeftIndices S K,
      T.leftTail true m upper q R x H * fastMonomial E m‖ ≤
      ∑ m ∈ dummyLeftIndices S K,
        (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (leftTail_norm_le T m upper hq hR hx hH)
      ((norm_fastMonomial_le E m).trans (pow_le_pow_left₀ (norm_nonneg _) hEfast _))
      (norm_nonneg _)
      (tsum_nonneg fun n => mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m n))
  have hright : ‖∑ n ∈ dummyRightIndices S K,
      T.rightTail true n upper q R x E * fastMonomial H n‖ ≤
      ∑ n ∈ dummyRightIndices S K,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (rightTail_norm_le T n upper hq hR hx hE)
      ((norm_fastMonomial_le H n).trans (pow_le_pow_left₀ (norm_nonneg _) hHfast _))
      (norm_nonneg _)
      (tsum_nonneg fun m => mul_nonneg (pow_nonneg hfast0 _) (T.majorant_nonnegative m n))
  have hdouble : ‖∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
        fastMonomial H n‖ ≤
      ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
        T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_mul]
    have hmaj := transformCoeff_le_majorant T upper hq hR hx m n
    exact mul_le_mul
      (mul_le_mul hmaj
        ((norm_fastMonomial_le E m).trans (pow_le_pow_left₀ (norm_nonneg _) hEfast _))
        (norm_nonneg _) (T.majorant_nonnegative m n))
      ((norm_fastMonomial_le H n).trans (pow_le_pow_left₀ (norm_nonneg _) hHfast _))
      (norm_nonneg _)
      (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg hfast0 _))
  have hpieces : (∑ m ∈ dummyLeftIndices S K,
        (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
      ((∑ n ∈ dummyRightIndices S K,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
      ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
        T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)) ≤
      explicitMixedMajorantConst T K := by
    unfold explicitMixedMajorantConst
    linarith [T.stateRadius_positive]
  calc ‖(∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
        (∑ n ∈ dummyRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n) -
        ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
            fastMonomial H n‖
      ≤ ‖(∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
          ∑ n ∈ dummyRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n‖ +
        ‖∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
            fastMonomial H n‖ := norm_sub_le _ _
    _ ≤ ‖∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m‖ +
        ‖∑ n ∈ dummyRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n‖ +
        ‖∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
            fastMonomial H n‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ explicitMixedMajorantConst T K := by
          linarith [hleft, hright, hdouble, hpieces]

private lemma retainedDrift_norm_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) :
    ‖retainedDrift T K upper q R x E H‖ ≤
      (∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K, T.majorant m k) *
        (‖E‖ + 1) ^ K * (‖H‖ + 1) ^ K := by
  let CapE : ℝ := (‖E‖ + 1) ^ K
  let CapH : ℝ := (‖H‖ + 1) ^ K
  unfold retainedDrift
  refine (norm_sum_le _ _).trans ?_
  have hEm : ∀ m ∈ dummyLeftIndices S K, ‖fastMonomial E m‖ ≤ CapE := by
    intro m hm
    exact fastMonomial_norm_le_add_one_pow E m
      ((degree_le_sideLeftCharge S m).trans ((mem_dummyLeftIndices_iff S K m).1 hm))
  have hHk : ∀ k ∈ dummyRightIndices S K, ‖fastMonomial H k‖ ≤ CapH := by
    intro k hk
    exact fastMonomial_norm_le_add_one_pow H k
      ((degree_le_sideRightCharge S k).trans ((mem_dummyRightIndices_iff S K k).1 hk))
  have hinner : ∀ m ∈ dummyLeftIndices S K,
      ‖∑ k ∈ dummyRightIndices S K,
        T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k‖ ≤
        (∑ k ∈ dummyRightIndices S K, T.majorant m k) * CapE * CapH := by
    intro m hm
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ k ∈ dummyRightIndices S K,
        ‖T.driftCoefficient upper q R (Fin.append m k) x * fastMonomial E m * fastMonomial H k‖ ≤
          T.majorant m k * CapE * CapH := by
      intro k hk
      rw [norm_mul, norm_mul]
      have hmaj := driftCoeff_le_majorant T upper hq hR hx m k
      exact mul_le_mul
        (mul_le_mul hmaj (hEm m hm) (norm_nonneg _) (T.majorant_nonnegative m k))
        (hHk k hk) (norm_nonneg _)
        (mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg (by linarith [norm_nonneg E]) _))
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    calc ∑ k ∈ dummyRightIndices S K, T.majorant m k * CapE * CapH
        = (∑ k ∈ dummyRightIndices S K, T.majorant m k * CapE) * CapH :=
          (Finset.sum_mul _ _ _).symm
      _ = ((∑ k ∈ dummyRightIndices S K, T.majorant m k) * CapE) * CapH := by
          congr 1
          exact (Finset.sum_mul _ _ _).symm
  refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
  calc ∑ m ∈ dummyLeftIndices S K,
        (∑ k ∈ dummyRightIndices S K, T.majorant m k) * CapE * CapH
      = (∑ m ∈ dummyLeftIndices S K,
          (∑ k ∈ dummyRightIndices S K, T.majorant m k) * CapE) * CapH :=
        (Finset.sum_mul _ _ _).symm
    _ = ((∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K, T.majorant m k) * CapE) *
          CapH := by
        congr 1
        exact (Finset.sum_mul _ _ _).symm

set_option maxHeartbeats 8000000 in
private lemma dummyEndpoint_sub_le
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K n : ℕ) (hnK : n ≤ K)
    (R : ℝ) (q Q : ℂ)
    (hq : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
      (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper)
    (hcut : max (128 * (passageMargin (additiveBRoomData S) + 1) ^ 2 + 64)
      (Real.exp (16 * (passageMargin (additiveBRoomData S) + 1) / additiveBChargeAngle0 Pc)) < ‖Q‖)
    (y : AdditiveBBoundedPoint S)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hR1 : ‖Q‖ ≤ 4 * 2 * R) (hR2 : R ≤ 4 * 2 * ‖Q‖)
    (uK uN : ℂ → ℝ → ℂ) (huK : IsDummyTruncatedFlow T K upper R q Q y uK)
    (huN : IsDummyTruncatedFlow T n upper R q Q y uN) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ‖w‖ < δ →
      ‖dummyEndpointValue T K upper R q Q y uK w -
          dummyEndpointValue T n upper R q Q y uN w‖ ≤
        C * ‖w‖ ^ (n + 1) := by
  have hy' := gapb_box_subset P hc'.le hy
  have hroom : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S) := by
    refine hcc.trans ?_
    unfold additiveBChargeCoreFraction
    refine div_le_self (additiveBChargeRoomFraction_pos _).le (one_le_pow₀ ?_)
    unfold additiveBChargeRadius
    have hd : (0 : ℝ) ≤ (additiveBRoomDenominator (additiveBRoomData S) : ℝ) := Nat.cast_nonneg _
    linarith
  have hM_pos : 0 < passageMargin (additiveBRoomData S) := by
    unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : 0 ≤ ∑ j, |((S.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((S.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hα_tilt : 2 * additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 := by
    have hhalf : additiveBChargeAngle0 Pc ≤ Pc.angle / 2 := min_le_left _ _
    have h2 : 2 * additiveBChargeAngle0 Pc ≤ Pc.angle := by linarith
    exact h2.trans Pc.angle_small
  have hα_sm : 2 * additiveBChargeAngle0 Pc ≤ 1 / 512 := by
    have h : additiveBChargeAngle0 Pc ≤ 1 / 1024 := min_le_right _ _
    linarith
  obtain ⟨hδ_sm, hδ_tilt, he, hd, hd_out, _⟩ :=
    boundedBox_radii_bounds_local P hc' hroom hy'
  let M : ℝ := passageMargin (additiveBRoomData S)
  let q0 : ℝ := ‖q‖
  let R0 : ℝ := 16 * R
  let center : ℂ := S.stateCenter
  let evec : ComplexSpace S.left.count := y.2.2.1
  let dvec : ComplexSpace S.right.count := y.2.2.2.1
  let p : ℂ := inverseAction (q, y.1, Q)
  let path : ℝ → ℂ := additiveBPassagePath M q y.1 Q
  let pathDeriv : ℝ → ℂ := additiveBPassagePathDeriv M q y.1 Q
  obtain ⟨hw0, hw1, _, hp_near, _, _, hbundle⟩ :=
    passagePath_polygon_and_deriv_local T.geometry
      (θ₀ := additiveBChargeTheta0 Pc) (s₀ := additiveBChargeSlope0 S Pc)
      (α₀ := additiveBChargeAngle0 Pc) (M_path := M)
      (R := R) (q := q) (Q := Q) (δ := y.1)
      (le_max_left _ _) hM_pos (le_max_right _ _)
      (additiveBChargeAngle0_pos Pc) hα_tilt hα_sm upper hq
      (by simpa [passagePathThreshold_local, M] using hcut) hδ_sm hδ_tilt
      (by linarith : ‖Q‖ ≤ 8 * R)
  have hq_re_pos : 0 < q.re := by
    have h3 : (3 : ℝ) ≤ additiveBChargeTheta0 Pc := by
      unfold additiveBChargeTheta0
      exact le_max_left _ _
    linarith [h3, hq.1]
  have hq_norm_pos : 0 < ‖q‖ := lt_of_lt_of_le hq_re_pos (Complex.re_le_norm q)
  have hQ_pos : 0 < ‖Q‖ := lt_trans (mul_pos (by norm_num : (0 : ℝ) < 3) hq_norm_pos) hq.2.1
  have hqR : ‖q‖ < 4 * R := by linarith [hq.2.1]
  have h4qR : 4 * q0 < R0 := by
    dsimp [q0, R0]
    linarith [hq.2.1, hR1]
  have hR_up : R ≤ 8 * ‖Q‖ := by linarith
  have hq_th : T.geometry.threshold < q0 := by
    dsimp [q0]
    have hθG : T.geometry.threshold < additiveBChargeTheta0 Pc :=
      lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
        (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
    exact lt_of_lt_of_le (lt_trans hθG hq.1) (Complex.re_le_norm q)
  have hq_inner : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper :=
    ⟨hq.1, hq.2.2.2.1⟩
  have hq3 : 3 < ‖q‖ :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hq.1) (Complex.re_le_norm q)
  have hq_poly : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q0 R0 upper := by
    have h := (hbundle 0 ⟨le_rfl, zero_le_one⟩).1
    simpa [path, hw0, q0, R0, M] using h
  have hp_poly : p ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q0 R0 upper := by
    have h := (hbundle 1 ⟨zero_le_one, le_rfl⟩).1
    simpa [path, hw1, p, q0, R0, M] using h
  have hp_lo : q0 / 2 ≤ ‖p‖ := by
    have h := (hbundle 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1
    simpa [path, hw1, q0, M] using h
  have hp_hi : ‖p‖ ≤ 2 * ‖Q‖ := by
    have h := (hbundle 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
    simpa [path, hw1, M] using h
  obtain ⟨hcontK, _, hdriftK, hinnerK, houterK, _, _, _, _⟩ :=
    dummyFlow_regular P hc' hcc Pc upper K hq hcut hy' hR1 hR2 huK
  obtain ⟨hcontN, _, hdriftN, hinnerN, _, _, _, _, _⟩ :=
    dummyFlow_regular P hc' hcc Pc upper n hq hcut hy' hR1 hR2 huN
  have hflowK := (isDummyTruncatedFlow_iff T K upper R q Q y uK).1 huK
  have hflowN := (isDummyTruncatedFlow_iff T n upper R q Q y uN).1 huN
  let ρK : ℝ := dummyRadius T K Q
  let ρN : ℝ := dummyRadius T n Q
  let ρ : ℝ := min ρK ρN
  have hρeqK : ρK = explicitDummyRadius T K Q := dummyRadius_eq_explicit T K Q
  have hρeqN : ρN = explicitDummyRadius T n Q := dummyRadius_eq_explicit T n Q
  have hρpos : 0 < ρ := lt_min (dummyRadius_pos T K Q) (dummyRadius_pos T n Q)
  let r : ℝ := ρ
  have hr : 0 < r := hρpos
  have hdom : ∀ (wL u : ℂ),
      wL ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
        T.geometry.tilt q0 R0 upper →
      ‖u - center‖ < T.stateRadius →
      passagePointB S q Q wL y u ∈ additiveBParameterDomain T.geometry S T.profileRadius
        T.parameterRadius T.stateRadius upper q0 R0 := by
    intro wL u hpoly hu
    simpa [q0, R0] using
      passagePointB_mem_parameterDomain_local P hc' hroom Pc upper hq_inner hqR hQ_pos hR_up hy'
        hpoly hu
  have hrExp : (r : ℂ) ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    have hnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr]
    rw [hnorm, ← hρeqK]
    have hrle : r ≤ ρK := min_le_left _ _
    have htwo : ρK < 2 * ρK := by linarith [dummyRadius_pos T K Q]
    linarith
  let Bpow : ℝ := (2 * (1 + ‖Q‖)) ^ explicitDummyPowerBound S
  have hBpow_r : Bpow * r ≤ 1 / 4 := by
    obtain ⟨_, hpow_B, _, _, _⟩ := explicitDummyRadius_scaled_bounds_local T K hrExp
    have hnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr]
    rw [hnorm] at hpow_B
    simpa [Bpow] using hpow_B.trans (min_le_left _ _)
  have hBpow0 : 0 ≤ Bpow := by
    have h1 : (0 : ℝ) ≤ 2 * (1 + ‖Q‖) := by linarith [norm_nonneg Q]
    simpa [Bpow] using pow_nonneg h1 _
  obtain ⟨_, _, _, hRightP, hprofP⟩ :=
    dummyFastProfiles_bounds_local (w_path := p) (p := p) T K hq3 hq.2.1 hp_lo hp_hi hp_near he hd hd_out
  have hInner_r : ‖innerRightProfilesB S q Q dvec (r : ℂ)‖ ≤ T.fastRadius / 4 :=
    (hprofP (r : ℂ) hrExp).1
  have hOuterP_r : ‖outerLeftProfilesB S q p evec (r : ℂ)‖ ≤ T.fastRadius / 4 :=
    (hprofP (r : ℂ) hrExp).2.2.2.1
  have hRight_p : ‖outerRightProfilesB S Q p dvec‖ < T.fastRadius := hRightP
  have hpathProf : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖outerRightProfilesB S Q (path τ) dvec‖ ≤ T.fastRadius * Bpow ∧
      ‖outerLeftProfilesB S q (path τ) evec (r : ℂ)‖ ≤ T.fastRadius / 4 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q),
        ‖outerLeftProfilesB S q (path τ) evec z‖ ≤ T.fastRadius * Bpow * ‖z‖ := by
    intro τ hτ
    have hlo : q0 / 2 ≤ ‖path τ‖ := by
      simpa [path, q0, M] using (hbundle τ hτ).2.2.2.1
    have hhi : ‖path τ‖ ≤ 2 * ‖Q‖ := by
      simpa [path, M] using (hbundle τ hτ).2.2.2.2.1
    obtain ⟨_, _, hRpath, _, hprof⟩ :=
      dummyFastProfiles_bounds_local (w_path := path τ) (p := p) T K hq3 hq.2.1 hlo hhi hp_near he hd hd_out
    refine ⟨?_, ?_, ?_⟩
    · simpa [Bpow] using hRpath
    · have hraw := (hprof (r : ℂ) hrExp).2.2.1
      have hnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr]
      rw [hnorm] at hraw
      have hle : ‖outerLeftProfilesB S q (path τ) evec (r : ℂ)‖ ≤ T.fastRadius * Bpow * r := by
        simpa [Bpow] using hraw
      have hfast : 0 ≤ T.fastRadius := T.fastRadius_positive.le
      calc ‖outerLeftProfilesB S q (path τ) evec (r : ℂ)‖
          ≤ T.fastRadius * Bpow * r := hle
        _ = T.fastRadius * (Bpow * r) := by ring
        _ ≤ T.fastRadius * (1 / 4) := mul_le_mul_of_nonneg_left hBpow_r hfast
        _ = T.fastRadius / 4 := by ring
    · intro z hz
      simpa [Bpow] using (hprof z hz).2.2.1
  let Mconst : ℝ := explicitMixedMajorantConst T K
  have hMconst_pos : 0 < Mconst := by simpa [Mconst] using explicitMixedMajorantConst_pos T K
  let sumMaj : ℝ := ∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K, T.majorant m k
  let sumMajFast : ℝ := ∑ m ∈ dummyLeftIndices S K, ∑ k ∈ dummyRightIndices S K,
    T.majorant m k * T.fastRadius ^ (∑ i, m i)
  have hsumMaj0 : 0 ≤ sumMaj := by
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => T.majorant_nonnegative m k
  have hsumFast0 : 0 ≤ sumMajFast := by
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (T.majorant_nonnegative m k) (pow_nonneg T.fastRadius_positive.le _)
  let capE : ℝ := T.fastRadius / 4 + 1
  let capH : ℝ := T.fastRadius * Bpow + 1
  have hcapE0 : 0 ≤ capE := by dsimp [capE]; linarith [T.fastRadius_positive]
  have hcapH0 : 0 ≤ capH := by
    dsimp [capH]
    exact add_nonneg (mul_nonneg T.fastRadius_positive.le hBpow0) zero_le_one
  let driftCap : ℝ := sumMaj * capE ^ K * capH ^ K
  let driftGap : ℝ := capH ^ K * sumMajFast
  have hdriftCap0 : 0 ≤ driftCap :=
    mul_nonneg (mul_nonneg hsumMaj0 (pow_nonneg hcapE0 _)) (pow_nonneg hcapH0 _)
  have hdriftGap0 : 0 ≤ driftGap := mul_nonneg (pow_nonneg hcapH0 _) hsumFast0
  let Γ : ℝ := 36 * (1 + ‖Q‖)
  have hΓ0 : 0 ≤ Γ := by dsimp [Γ]; linarith [norm_nonneg Q]
  let Ld : ℝ := 4 * driftCap / T.stateRadius
  let Lo : ℝ := 4 * Mconst / T.stateRadius
  have hLd0 : 0 ≤ Ld := div_nonneg (by linarith [hdriftCap0]) T.stateRadius_positive.le
  have hLo0 : 0 ≤ Lo := div_nonneg (by linarith [hMconst_pos]) T.stateRadius_positive.le
  let Acoeff : ℝ := Γ * Ld
  let Bcoeff : ℝ := Γ * driftGap
  have hA0 : 0 ≤ Acoeff := mul_nonneg hΓ0 hLd0
  have hBcoeff0 : 0 ≤ Bcoeff := mul_nonneg hΓ0 hdriftGap0
  let initCoeff : ℝ := (8 / 3) * Mconst
  let gapCoeff : ℝ := 2 * Mconst
  let Ctot : ℝ := (initCoeff + Bcoeff) * Real.exp Acoeff * (1 + Lo) + gapCoeff
  have hpair : ∀ u, passagePointB S q Q q y u =
      ((passagePointB S q Q q y center).1, u) := fun _ => rfl
  let fTail : ℂ → ℂ := fun u =>
    T.rightTail true (0 : Fin S.right.count → ℕ) upper q0 R0
      ((passagePointB S q Q q y center).1, u) evec
  let f0 : ℂ → ℂ := fun u => innerTransformB T n upper q0 R0 q Q y 0 u
  have hHzero : innerRightProfilesB S q Q dvec (0 : ℂ) = 0 := by
    ext j
    unfold innerRightProfilesB
    rw [zero_pow (Nat.one_le_iff_ne_zero.mp (S.right.positive j))]
    simp
  have hf0_eq : ∀ u, ‖u - center‖ < T.stateRadius → f0 u = fTail u := by
    intro u hu
    have hx := hdom q u hq_poly hu
    have hrt := retainedTransform_zero_right T n upper hq_th h4qR hx evec
    unfold f0 fTail innerTransformB
    rw [hpair u, hHzero]
    exact hrt
  have hf0_an : AnalyticOnNhd ℂ f0 (Metric.ball center T.stateRadius) := by
    intro u hu
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρN) := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_zero]
      exact mul_pos (by norm_num) (dummyRadius_pos T n Q)
    have hcomp := (hinnerN (0, u) ⟨h0, hu⟩).comp (analyticAt_const.prod analyticAt_id)
    refine hcomp.congr (Filter.Eventually.of_forall fun v => ?_)
    simp [f0, q0, R0, Function.comp_apply]
  have hhalf_lt : ∀ {u : ℂ}, ‖u - center‖ ≤ T.stateRadius / 2 → ‖u - center‖ < T.stateRadius := by
    intro u hu
    linarith [T.stateRadius_positive]
  have h34_lt : ∀ {u : ℂ}, ‖u - center‖ ≤ 3 * T.stateRadius / 4 → ‖u - center‖ < T.stateRadius := by
    intro u hu
    linarith [T.stateRadius_positive]
  have hderiv0 : ∀ z ∈ Metric.closedBall center (T.stateRadius / 2), ‖deriv f0 z‖ ≤ 1 / 8 := by
    intro z hz
    have hzlt : ‖z - center‖ < T.stateRadius := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact hhalf_lt hz
    have hzball : z ∈ Metric.ball center T.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzlt
    have hx := hdom q z hq_poly hzlt
    have hsmall := T.pure_left_small upper q0 R0 (passagePointB S q Q q y z) evec hq_th h4qR hx he
    have hfun : deriv fTail z =
        deriv (fun v => T.rightTail true (0 : Fin S.right.count → ℕ) upper q0 R0
          ((passagePointB S q Q q y z).1, v) evec) z := by
      congr 1
    have hbound : ‖deriv fTail z‖ ≤ 1 / 8 := by
      rw [hfun]
      simpa [passagePointB] using hsmall.2
    have heq : Filter.EventuallyEq (nhds z) f0 fTail :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzball)
        fun u hu => hf0_eq u (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
    rw [heq.deriv_eq]
    exact hbound
  have hdiff0 : ∀ z ∈ Metric.closedBall center (T.stateRadius / 2), DifferentiableAt ℂ f0 z := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hf0_an z (by simpa [Metric.mem_ball, dist_eq_norm] using hhalf_lt hz)).differentiableAt
  have hlip0 : ∀ u v : ℂ, ‖u - center‖ ≤ T.stateRadius / 2 → ‖v - center‖ ≤ T.stateRadius / 2 →
      ‖f0 u - f0 v‖ ≤ (1 / 8) * ‖u - v‖ := by
    intro u v hu hv
    have hu_mem : u ∈ Metric.closedBall center (T.stateRadius / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hv_mem : v ∈ Metric.closedBall center (T.stateRadius / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    simpa [dist_eq_norm] using
      (convex_closedBall center (T.stateRadius / 2)).norm_image_sub_le_of_norm_deriv_le
        hdiff0 hderiv0 hv_mem hu_mem
  let sComp : Set (ℂ × ℂ) :=
    Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall center (3 * T.stateRadius / 4)
  let fN : ℂ × ℂ → ℂ := fun pu => innerTransformB T n upper q0 R0 q Q y pu.1 pu.2
  have hsSub : sComp ⊆ Metric.ball (0 : ℂ) (2 * ρN) ×ˢ Metric.ball center T.stateRadius := by
    intro pu hpu
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      have hle : ‖pu.1‖ ≤ ρ := by
        simpa [sComp, Metric.mem_closedBall, dist_eq_norm, sub_zero] using hpu.1
      have htwo : ρ < 2 * ρN := by
        have hleN : ρ ≤ ρN := min_le_right _ _
        linarith [dummyRadius_pos T n Q]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖pu.2 - center‖ ≤ 3 * T.stateRadius / 4 := by
        simpa [sComp, Metric.mem_closedBall, dist_eq_norm] using hpu.2
      linarith [T.stateRadius_positive]
  have hUc : UniformContinuousOn fN sComp := by
    have hcont : ContinuousOn fN
        (Metric.ball (0 : ℂ) (2 * ρN) ×ˢ Metric.ball center T.stateRadius) := by
      simpa [fN, q0, R0] using hinnerN.continuousOn
    exact ((isCompact_closedBall (0 : ℂ) ρ).prod
      (isCompact_closedBall center (3 * T.stateRadius / 4))).uniformContinuousOn_of_continuous
      (hcont.mono hsSub)
  obtain ⟨δuc, hδuc, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp hUc (T.stateRadius / 32)
      (div_pos T.stateRadius_positive (by norm_num))
  let δ : ℝ := min ρ δuc
  have hδpos : 0 < δ := lt_min hρpos hδuc
  let Cans : ℝ := Ctot / r ^ (n + 1)
  refine ⟨Cans, δ, hδpos, ?_⟩
  intro w hw
  have hwρ : ‖w‖ < ρ := lt_of_lt_of_le hw (min_le_left _ _)
  have hwδ : ‖w‖ < δuc := lt_of_lt_of_le hw (min_le_right _ _)
  have hwr : ‖w‖ < r := hwρ
  have hP : ‖w‖ ≤ r := hwr.le
  have hwK : w ∈ Metric.ball (0 : ℂ) (2 * ρK) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    have hrle : r ≤ ρK := min_le_left _ _
    have htwo : ρK < 2 * ρK := by linarith [dummyRadius_pos T K Q]
    linarith
  have hwN : w ∈ Metric.ball (0 : ℂ) (2 * ρN) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    have hrle : r ≤ ρN := min_le_right _ _
    have htwo : ρN < 2 * ρN := by linarith [dummyRadius_pos T n Q]
    linarith
  have hwExp : w ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) := by
    simpa [hρeqK] using hwK
  let ratio : ℝ := (‖w‖ / r) ^ (n + 1)
  have hratio0 : 0 ≤ ratio := pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  have hhalf_le_34 : T.stateRadius / 2 ≤ 3 * T.stateRadius / 4 := by
    linarith [T.stateRadius_positive]
  have hInner_w : ‖innerRightProfilesB S q Q dvec w‖ < T.fastRadius := by
    have hle := (hprofP w hwExp).1
    linarith [T.fastRadius_positive]
  have hOuterP_w : ‖outerLeftProfilesB S q p evec w‖ < T.fastRadius := by
    have hle := (hprofP w hwExp).2.2.2.1
    linarith [T.fastRadius_positive]
  let Aright : ComplexSpace S.right.count := fun j =>
    dvec j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log q - Complex.log Q))
  have hHdef : innerRightProfilesB S q Q dvec w = fun j => Aright j * w ^ S.right.weight j := by
    ext j; rfl
  have hAr : ‖fun j => Aright j * (r : ℂ) ^ S.right.weight j‖ ≤ T.fastRadius / 4 := by
    have hEq : innerRightProfilesB S q Q dvec (r : ℂ) =
        fun j => Aright j * (r : ℂ) ^ S.right.weight j := by
      ext j; rfl
    simpa [hEq] using hInner_r
  have hvalDiff : ∀ u, ‖u - center‖ ≤ 3 * T.stateRadius / 4 →
      ‖innerTransformB T n upper q0 R0 q Q y w u - f0 u‖ ≤ T.stateRadius / 32 := by
    intro u hu
    have hu34 : u ∈ Metric.closedBall center (3 * T.stateRadius / 4) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hwcl : w ∈ Metric.closedBall (0 : ℂ) ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hwρ.le
    have h0cl : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hρpos.le
    have hx : (w, u) ∈ sComp := ⟨hwcl, hu34⟩
    have hy0 : ((0 : ℂ), u) ∈ sComp := ⟨h0cl, hu34⟩
    have hdist : dist (w, u) ((0 : ℂ), u) = ‖w‖ := by
      rw [dist_eq_norm, Prod.norm_def]
      simp [sub_self, norm_zero, max_eq_left (norm_nonneg w)]
    have hlt := hclose (w, u) hx ((0 : ℂ), u) hy0 (by simpa [hdist] using hwδ)
    have hlt' : ‖fN (w, u) - fN (0, u)‖ < T.stateRadius / 32 := by
      simpa [dist_eq_norm] using hlt
    simpa [fN, f0, q0, R0] using hlt'.le
  have hAnDiff : AnalyticOnNhd ℂ (fun u => innerTransformB T n upper q0 R0 q Q y w u - f0 u)
      (Metric.ball center T.stateRadius) := by
    intro u hu
    have hslice : AnalyticAt ℂ (fun v => innerTransformB T n upper q0 R0 q Q y w v) u := by
      have hcomp := (hinnerN (w, u) ⟨hwN, hu⟩).comp (analyticAt_const.prod analyticAt_id)
      refine hcomp.congr (Filter.Eventually.of_forall fun v => ?_)
      simp [q0, R0, Function.comp_apply]
    exact hslice.sub (hf0_an u hu)
  have hlipDiff : ∀ u v : ℂ, ‖u - center‖ ≤ T.stateRadius / 2 → ‖v - center‖ ≤ T.stateRadius / 2 →
      ‖(innerTransformB T n upper q0 R0 q Q y w u - f0 u) -
          (innerTransformB T n upper q0 R0 q Q y w v - f0 v)‖ ≤
        (1 / 8) * ‖u - v‖ := by
    intro u v hu hv
    have hB : ∀ z ∈ Metric.closedBall center (3 * T.stateRadius / 4),
        ‖innerTransformB T n upper q0 R0 q Q y w z - f0 z‖ ≤ T.stateRadius / 32 :=
      fun z hz => hvalDiff z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    have hraw := lipschitz_of_analytic_bound T.stateRadius_positive hAnDiff hB u v hu hv
    have hconst : 4 * max (T.stateRadius / 32) 0 / T.stateRadius = (1 / 8 : ℝ) := by
      rw [max_eq_left (div_nonneg T.stateRadius_positive.le (by norm_num : (0 : ℝ) ≤ 32))]
      field_simp [T.stateRadius_positive.ne']
      ring
    simpa [hconst] using hraw
  have hlip14 : ∀ u v : ℂ, ‖u - center‖ ≤ T.stateRadius / 2 → ‖v - center‖ ≤ T.stateRadius / 2 →
      ‖innerTransformB T n upper q0 R0 q Q y w u -
          innerTransformB T n upper q0 R0 q Q y w v‖ ≤
        (1 / 4) * ‖u - v‖ := by
    intro u v hu hv
    have h1 := hlipDiff u v hu hv
    have h2 := hlip0 u v hu hv
    calc ‖innerTransformB T n upper q0 R0 q Q y w u -
          innerTransformB T n upper q0 R0 q Q y w v‖
        = ‖(innerTransformB T n upper q0 R0 q Q y w u - f0 u) -
            (innerTransformB T n upper q0 R0 q Q y w v - f0 v) + (f0 u - f0 v)‖ := by
          congr 1
          ring
      _ ≤ ‖(innerTransformB T n upper q0 R0 q Q y w u - f0 u) -
            (innerTransformB T n upper q0 R0 q Q y w v - f0 v)‖ + ‖f0 u - f0 v‖ := norm_add_le _ _
      _ ≤ (1 / 8) * ‖u - v‖ + (1 / 8) * ‖u - v‖ := add_le_add h1 h2
      _ = (1 / 4) * ‖u - v‖ := by ring
  let uK0 : ℂ := uK w 0
  let uN0 : ℂ := uN w 0
  have huK0_half : ‖uK0 - center‖ ≤ T.stateRadius / 2 :=
    ((hflowK.2.2 w (by simpa [ρK] using hwK)).2 0 ⟨le_rfl, zero_le_one⟩).1
  have huN0_half : ‖uN0 - center‖ ≤ T.stateRadius / 2 :=
    ((hflowN.2.2 w (by simpa [ρN] using hwN)).2 0 ⟨le_rfl, zero_le_one⟩).1
  have heqK : uK0 + innerTransformB T K upper q0 R0 q Q y w uK0 = y.2.2.2.2.1 := by
    simpa [uK0, q0, R0] using (hflowK.2.2 w (by simpa [ρK] using hwK)).1
  have heqN : uN0 + innerTransformB T n upper q0 R0 q Q y w uN0 = y.2.2.2.2.1 := by
    simpa [uN0, q0, R0] using (hflowN.2.2 w (by simpa [ρN] using hwN)).1
  have hΔeq : uK0 - uN0 =
      innerTransformB T n upper q0 R0 q Q y w uN0 -
        innerTransformB T K upper q0 R0 q Q y w uK0 := by
    have huKeq := eq_sub_of_add_eq' heqK
    have huNeq := eq_sub_of_add_eq' heqN
    rw [huKeq, huNeq]
    ring
  have hxK0 := hdom q uK0 hq_poly (hhalf_lt huK0_half)
  have hgap0 : ‖innerTransformB T n upper q0 R0 q Q y w uK0 -
      innerTransformB T K upper q0 R0 q Q y w uK0‖ ≤ gapCoeff * ratio := by
    have hpow := retainedTransform_powerRight_sub_le T K n hnK upper hq_th h4qR hxK0 he hr hP hAr
      hHdef hInner_w
    have hrev : ‖innerTransformB T n upper q0 R0 q Q y w uK0 -
        innerTransformB T K upper q0 R0 q Q y w uK0‖ =
        ‖innerTransformB T K upper q0 R0 q Q y w uK0 -
          innerTransformB T n upper q0 R0 q Q y w uK0‖ := norm_sub_rev _ _
    rw [hrev]
    simpa [innerTransformB, gapCoeff, Mconst, ratio, q0, R0] using hpow
  have hΔ0 : ‖uK0 - uN0‖ ≤ initCoeff * ratio := by
    have hlip := hlip14 uN0 uK0 huN0_half huK0_half
    have hlip' : ‖innerTransformB T n upper q0 R0 q Q y w uN0 -
        innerTransformB T n upper q0 R0 q Q y w uK0‖ ≤ (1 / 4) * ‖uK0 - uN0‖ := by
      simpa [norm_sub_rev] using hlip
    have hsplit : innerTransformB T n upper q0 R0 q Q y w uN0 -
        innerTransformB T K upper q0 R0 q Q y w uK0 =
        (innerTransformB T n upper q0 R0 q Q y w uN0 -
          innerTransformB T n upper q0 R0 q Q y w uK0) +
        (innerTransformB T n upper q0 R0 q Q y w uK0 -
          innerTransformB T K upper q0 R0 q Q y w uK0) := by ring
    have htri : ‖uK0 - uN0‖ ≤ (1 / 4) * ‖uK0 - uN0‖ + gapCoeff * ratio := by
      calc ‖uK0 - uN0‖ = ‖(innerTransformB T n upper q0 R0 q Q y w uN0 -
            innerTransformB T n upper q0 R0 q Q y w uK0) +
            (innerTransformB T n upper q0 R0 q Q y w uK0 -
              innerTransformB T K upper q0 R0 q Q y w uK0)‖ := by
            rw [hΔeq, hsplit]
        _ ≤ ‖innerTransformB T n upper q0 R0 q Q y w uN0 -
              innerTransformB T n upper q0 R0 q Q y w uK0‖ +
            ‖innerTransformB T n upper q0 R0 q Q y w uK0 -
              innerTransformB T K upper q0 R0 q Q y w uK0‖ := norm_add_le _ _
        _ ≤ (1 / 4) * ‖uK0 - uN0‖ + gapCoeff * ratio := add_le_add hlip' hgap0
    have h34 : (3 / 4) * ‖uK0 - uN0‖ ≤ gapCoeff * ratio := by linarith
    have hmul := mul_le_mul_of_nonneg_left h34 (by norm_num : (0 : ℝ) ≤ 4 / 3)
    have hcoef : (4 / 3 : ℝ) * (3 / 4) = 1 := by norm_num
    calc ‖uK0 - uN0‖ = (4 / 3) * ((3 / 4) * ‖uK0 - uN0‖) := by rw [← mul_assoc, hcoef, one_mul]
      _ ≤ (4 / 3) * (gapCoeff * ratio) := hmul
      _ = initCoeff * ratio := by
          dsimp [initCoeff, gapCoeff]
          ring
  let δfun : ℝ → ℂ := fun τ => uK w τ - uN w τ
  let δ' : ℝ → ℂ := fun τ =>
    pathDeriv τ * driftB T K upper q0 R0 q Q (path τ) y w (uK w τ) -
      pathDeriv τ * driftB T n upper q0 R0 q Q (path τ) y w (uN w τ)
  have hslice : ContinuousOn (fun τ : ℝ => (w, τ)) (Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hδ'c : ContinuousOn δ' (Icc (0 : ℝ) 1) := by
    have hK : ContinuousOn (fun τ : ℝ =>
        pathDeriv τ * driftB T K upper q0 R0 q Q (path τ) y w (uK w τ)) (Icc (0 : ℝ) 1) := by
      have hmaps : Set.MapsTo (fun τ : ℝ => (w, τ)) (Icc (0 : ℝ) 1)
          (Metric.ball (0 : ℂ) (2 * ρK) ×ˢ Icc (0 : ℝ) 1) := fun τ hτ => ⟨hwK, hτ⟩
      refine (hcontK.comp hslice hmaps).congr ?_
      intro τ _
      simp [path, pathDeriv, q0, R0, M, Function.comp_apply]
    have hN : ContinuousOn (fun τ : ℝ =>
        pathDeriv τ * driftB T n upper q0 R0 q Q (path τ) y w (uN w τ)) (Icc (0 : ℝ) 1) := by
      have hmaps : Set.MapsTo (fun τ : ℝ => (w, τ)) (Icc (0 : ℝ) 1)
          (Metric.ball (0 : ℂ) (2 * ρN) ×ˢ Icc (0 : ℝ) 1) := fun τ hτ => ⟨hwN, hτ⟩
      refine (hcontN.comp hslice hmaps).congr ?_
      intro τ _
      simp [path, pathDeriv, q0, R0, M, Function.comp_apply]
    refine (hK.sub hN).congr ?_
    intro τ _
    rfl
  have hderivδ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt δfun (δ' s) (Icc (0 : ℝ) 1) s := by
    intro s hs
    have hK := ((hflowK.2.2 w (by simpa [ρK] using hwK)).2 s hs).2
    have hN := ((hflowN.2.2 w (by simpa [ρN] using hwN)).2 s hs).2
    exact (hK.sub hN).congr (fun _ _ => rfl) rfl
  have hstateτ : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖uK w τ - center‖ ≤ T.stateRadius / 2 ∧ ‖uN w τ - center‖ ≤ T.stateRadius / 2 := by
    intro τ hτ
    exact ⟨((hflowK.2.2 w (by simpa [ρK] using hwK)).2 τ hτ).1,
      ((hflowN.2.2 w (by simpa [ρN] using hwN)).2 τ hτ).1⟩
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖δ' s‖ ≤ Acoeff * ‖δfun s‖ + Bcoeff * ratio := by
    intro s hs
    have hΓs : ‖pathDeriv s‖ ≤ Γ := by
      simpa [pathDeriv, Γ, M] using (hbundle s hs).2.2.2.2.2.1
    have hpoly_s : path s ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
        T.geometry.tilt q0 R0 upper := by
      simpa [path, q0, R0, M] using (hbundle s hs).1
    have huKs := (hstateτ s hs).1
    have huNs := (hstateτ s hs).2
    let EK : ComplexSpace S.left.count := outerLeftProfilesB S q (path s) evec w
    let HK : ComplexSpace S.right.count := outerRightProfilesB S Q (path s) dvec
    have hEK_le : ‖EK‖ ≤ T.fastRadius / 4 := by
      have hraw := (hpathProf s hs).2.2 w hwExp
      have hfast : 0 ≤ T.fastRadius := T.fastRadius_positive.le
      calc ‖EK‖ ≤ T.fastRadius * Bpow * ‖w‖ := hraw
        _ ≤ T.fastRadius * Bpow * r :=
            mul_le_mul_of_nonneg_left hP (mul_nonneg hfast hBpow0)
        _ = T.fastRadius * (Bpow * r) := by ring
        _ ≤ T.fastRadius * (1 / 4) := mul_le_mul_of_nonneg_left hBpow_r hfast
        _ = T.fastRadius / 4 := by ring
    have hHK_le : ‖HK‖ ≤ T.fastRadius * Bpow := (hpathProf s hs).1
    have hEK1 : ‖EK‖ + 1 ≤ capE := by dsimp [capE]; linarith [hEK_le]
    have hHK1 : ‖HK‖ + 1 ≤ capH := by dsimp [capH]; linarith [hHK_le]
    have hpowE : (‖EK‖ + 1) ^ K ≤ capE ^ K := pow_le_pow_left₀ (by linarith [norm_nonneg EK]) hEK1 _
    have hpowH : (‖HK‖ + 1) ^ K ≤ capH ^ K := pow_le_pow_left₀ (by linarith [norm_nonneg HK]) hHK1 _
    have hxU : ∀ u, ‖u - center‖ ≤ 3 * T.stateRadius / 4 →
        passagePointB S q Q (path s) y u ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q0 R0 :=
      fun u hu => hdom (path s) u hpoly_s (h34_lt hu)
    have hval : ∀ z ∈ Metric.closedBall center (3 * T.stateRadius / 4),
        ‖driftB T K upper q0 R0 q Q (path s) y w z‖ ≤ driftCap := by
      intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hnorm := retainedDrift_norm_le T K upper hq_th h4qR (hxU u hu) EK HK
      have hstep1 : sumMaj * (‖EK‖ + 1) ^ K ≤ sumMaj * capE ^ K :=
        mul_le_mul_of_nonneg_left hpowE hsumMaj0
      have hstep2 : sumMaj * (‖EK‖ + 1) ^ K * (‖HK‖ + 1) ^ K ≤
          sumMaj * capE ^ K * (‖HK‖ + 1) ^ K :=
        mul_le_mul_of_nonneg_right hstep1 (pow_nonneg (by linarith [norm_nonneg HK]) _)
      have hstep3 : sumMaj * capE ^ K * (‖HK‖ + 1) ^ K ≤ sumMaj * capE ^ K * capH ^ K :=
        mul_le_mul_of_nonneg_left hpowH (mul_nonneg hsumMaj0 (pow_nonneg hcapE0 _))
      have hchain : sumMaj * (‖EK‖ + 1) ^ K * (‖HK‖ + 1) ^ K ≤ driftCap := by
        exact hstep2.trans hstep3
      simpa [driftB, driftCap, sumMaj, q0, R0] using hnorm.trans hchain
    have hAn : AnalyticOnNhd ℂ (fun u => driftB T K upper q0 R0 q Q (path s) y w u)
        (Metric.ball center T.stateRadius) := by
      intro u hu
      have hcomp := (hdriftK s hs (w, u) ⟨hwK, hu⟩).comp (analyticAt_const.prod analyticAt_id)
      refine hcomp.congr (Filter.Eventually.of_forall fun v => ?_)
      simp [q0, R0, path, M, Function.comp_apply]
    have hLipRaw := lipschitz_of_analytic_bound T.stateRadius_positive hAn hval (uK w s) (uN w s)
      huKs huNs
    have hLd_eq : 4 * max driftCap 0 / T.stateRadius = Ld := by
      rw [max_eq_left hdriftCap0]
    have hLip : ‖driftB T K upper q0 R0 q Q (path s) y w (uK w s) -
        driftB T K upper q0 R0 q Q (path s) y w (uN w s)‖ ≤ Ld * ‖δfun s‖ := by
      simpa [hLd_eq, δfun] using hLipRaw
    have hxN := hdom (path s) (uN w s) hpoly_s (hhalf_lt huNs)
    let Aleft : ComplexSpace S.left.count := fun j =>
      evec j * Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log (path s) - Complex.log q))
    have hEdef : EK = fun j => Aleft j * w ^ S.left.weight j := by
      ext j; rfl
    have hArL : ‖fun j => Aleft j * (r : ℂ) ^ S.left.weight j‖ ≤ T.fastRadius / 4 := by
      have hEq : outerLeftProfilesB S q (path s) evec (r : ℂ) =
          fun j => Aleft j * (r : ℂ) ^ S.left.weight j := by
        ext j; rfl
      simpa [hEq] using (hpathProf s hs).2.1
    have hpowD := retainedDrift_powerLeft_sub_le T K n hnK upper hq_th h4qR hxN hr hP hArL hEdef HK
    have hpowHcap : (‖HK‖ + 1) ^ K * sumMajFast ≤ driftGap := by
      dsimp [driftGap]
      exact mul_le_mul_of_nonneg_right hpowH hsumFast0
    have hinh : ‖driftB T K upper q0 R0 q Q (path s) y w (uN w s) -
        driftB T n upper q0 R0 q Q (path s) y w (uN w s)‖ ≤ driftGap * ratio := by
      have hbase : ‖driftB T K upper q0 R0 q Q (path s) y w (uN w s) -
          driftB T n upper q0 R0 q Q (path s) y w (uN w s)‖ ≤
          (‖HK‖ + 1) ^ K * sumMajFast * ratio := by
        simpa [driftB, ratio, sumMajFast, q0, R0] using hpowD
      calc ‖driftB T K upper q0 R0 q Q (path s) y w (uN w s) -
            driftB T n upper q0 R0 q Q (path s) y w (uN w s)‖
          ≤ (‖HK‖ + 1) ^ K * sumMajFast * ratio := hbase
        _ ≤ driftGap * ratio := mul_le_mul_of_nonneg_right hpowHcap hratio0
    have hsum : ‖driftB T K upper q0 R0 q Q (path s) y w (uK w s) -
        driftB T n upper q0 R0 q Q (path s) y w (uN w s)‖ ≤
        Ld * ‖δfun s‖ + driftGap * ratio := by
      have hsplit : driftB T K upper q0 R0 q Q (path s) y w (uK w s) -
          driftB T n upper q0 R0 q Q (path s) y w (uN w s) =
          (driftB T K upper q0 R0 q Q (path s) y w (uK w s) -
            driftB T K upper q0 R0 q Q (path s) y w (uN w s)) +
          (driftB T K upper q0 R0 q Q (path s) y w (uN w s) -
            driftB T n upper q0 R0 q Q (path s) y w (uN w s)) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hLip hinh)
    have hmulΓ : ‖pathDeriv s‖ * (Ld * ‖δfun s‖ + driftGap * ratio) ≤
        Γ * (Ld * ‖δfun s‖ + driftGap * ratio) :=
      mul_le_mul_of_nonneg_right hΓs (add_nonneg (mul_nonneg hLd0 (norm_nonneg _))
        (mul_nonneg hdriftGap0 hratio0))
    have hfac : δ' s = pathDeriv s *
        (driftB T K upper q0 R0 q Q (path s) y w (uK w s) -
          driftB T n upper q0 R0 q Q (path s) y w (uN w s)) := by
      unfold δ'
      ring
    calc ‖δ' s‖ = ‖pathDeriv s *
          (driftB T K upper q0 R0 q Q (path s) y w (uK w s) -
            driftB T n upper q0 R0 q Q (path s) y w (uN w s))‖ := by rw [hfac]
      _ = ‖pathDeriv s‖ * ‖driftB T K upper q0 R0 q Q (path s) y w (uK w s) -
            driftB T n upper q0 R0 q Q (path s) y w (uN w s)‖ := norm_mul _ _
      _ ≤ ‖pathDeriv s‖ * (Ld * ‖δfun s‖ + driftGap * ratio) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ ≤ Γ * (Ld * ‖δfun s‖ + driftGap * ratio) := hmulΓ
      _ = Acoeff * ‖δfun s‖ + Bcoeff * ratio := by
          dsimp [Acoeff, Bcoeff]
          ring
  have hgr := norm_le_exp_mul_of_deriv_le hA0 (mul_nonneg hBcoeff0 hratio0) hδ'c hderivδ hbd
  have hΔ1 : ‖δfun 1‖ ≤ (‖δfun 0‖ + Bcoeff * ratio) * Real.exp Acoeff :=
    hgr 1 ⟨zero_le_one, le_rfl⟩
  have hδ0 : ‖δfun 0‖ ≤ initCoeff * ratio := by simpa [δfun, uK0, uN0] using hΔ0
  have hΔ1r : ‖δfun 1‖ ≤ (initCoeff + Bcoeff) * ratio * Real.exp Acoeff := by
    have hsum0 : ‖δfun 0‖ + Bcoeff * ratio ≤ (initCoeff + Bcoeff) * ratio := by
      calc ‖δfun 0‖ + Bcoeff * ratio ≤ initCoeff * ratio + Bcoeff * ratio :=
          add_le_add_left hδ0 _
        _ = (initCoeff + Bcoeff) * ratio := by ring
    have hexp0 : 0 ≤ Real.exp Acoeff := (Real.exp_pos _).le
    calc ‖δfun 1‖ ≤ (‖δfun 0‖ + Bcoeff * ratio) * Real.exp Acoeff := hΔ1
      _ ≤ ((initCoeff + Bcoeff) * ratio) * Real.exp Acoeff :=
          mul_le_mul_of_nonneg_right hsum0 hexp0
      _ = (initCoeff + Bcoeff) * ratio * Real.exp Acoeff := by ring
  let uK1 : ℂ := uK w 1
  let uN1 : ℂ := uN w 1
  have huK1_half : ‖uK1 - center‖ ≤ T.stateRadius / 2 := by
    simpa [uK1] using (hstateτ 1 ⟨zero_le_one, le_rfl⟩).1
  have huN1_half : ‖uN1 - center‖ ≤ T.stateRadius / 2 := by
    simpa [uN1] using (hstateτ 1 ⟨zero_le_one, le_rfl⟩).2
  have houter_le : ∀ z ∈ Metric.closedBall center (3 * T.stateRadius / 4),
      ‖outerTransformB T K upper q0 R0 q Q p y w z‖ ≤ Mconst := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hx := hdom p u hp_poly (h34_lt hu)
    simpa [outerTransformB, Mconst, q0, R0] using
      retainedTransform_norm_le T K upper hq_th h4qR hx hOuterP_w hRight_p
  have hAnO : AnalyticOnNhd ℂ (fun u => outerTransformB T K upper q0 R0 q Q p y w u)
      (Metric.ball center T.stateRadius) := by
    intro u hu
    have hcomp := (houterK (w, u) ⟨hwK, hu⟩).comp (analyticAt_const.prod analyticAt_id)
    refine hcomp.congr (Filter.Eventually.of_forall fun v => ?_)
    simp [q0, R0, p, Function.comp_apply]
  have hLipOraw := lipschitz_of_analytic_bound T.stateRadius_positive hAnO houter_le uK1 uN1
    huK1_half huN1_half
  have hLo_eq : 4 * max Mconst 0 / T.stateRadius = Lo := by
    rw [max_eq_left hMconst_pos.le]
  have hLipO : ‖outerTransformB T K upper q0 R0 q Q p y w uK1 -
      outerTransformB T K upper q0 R0 q Q p y w uN1‖ ≤ Lo * ‖uK1 - uN1‖ := by
    simpa [hLo_eq] using hLipOraw
  let Aout : ComplexSpace S.left.count := fun j =>
    evec j * Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log p - Complex.log q))
  have hEdefO : outerLeftProfilesB S q p evec w = fun j => Aout j * w ^ S.left.weight j := by
    ext j; rfl
  have hArO : ‖fun j => Aout j * (r : ℂ) ^ S.left.weight j‖ ≤ T.fastRadius / 4 := by
    have hEq : outerLeftProfilesB S q p evec (r : ℂ) =
        fun j => Aout j * (r : ℂ) ^ S.left.weight j := by
      ext j; rfl
    simpa [hEq] using hOuterP_r
  have hxN1 := hdom p uN1 hp_poly (hhalf_lt huN1_half)
  have hgapO : ‖outerTransformB T K upper q0 R0 q Q p y w uN1 -
      outerTransformB T n upper q0 R0 q Q p y w uN1‖ ≤ gapCoeff * ratio := by
    have hpow := retainedTransform_powerLeft_sub_le T K n hnK upper hq_th h4qR hxN1 hRight_p hr hP
      hArO hEdefO hOuterP_w
    simpa [outerTransformB, gapCoeff, Mconst, ratio, q0, R0] using hpow
  have hΔu1 : ‖uK1 - uN1‖ = ‖δfun 1‖ := by simp [uK1, uN1, δfun]
  have hend : ‖dummyEndpointValue T K upper R q Q y uK w -
      dummyEndpointValue T n upper R q Q y uN w‖ ≤ Ctot * ratio := by
    have hEK := dummyEndpointValue_eq T K upper R q Q y uK w
    have hEN := dummyEndpointValue_eq T n upper R q Q y uN w
    have hsub : dummyEndpointValue T K upper R q Q y uK w -
        dummyEndpointValue T n upper R q Q y uN w =
        (uK1 - uN1) +
          (outerTransformB T K upper q0 R0 q Q p y w uK1 -
            outerTransformB T n upper q0 R0 q Q p y w uN1) := by
      rw [hEK, hEN]
      simp [uK1, uN1, q0, R0, p]
      ring
    have hsplit : outerTransformB T K upper q0 R0 q Q p y w uK1 -
        outerTransformB T n upper q0 R0 q Q p y w uN1 =
        (outerTransformB T K upper q0 R0 q Q p y w uK1 -
          outerTransformB T K upper q0 R0 q Q p y w uN1) +
        (outerTransformB T K upper q0 R0 q Q p y w uN1 -
          outerTransformB T n upper q0 R0 q Q p y w uN1) := by ring
    have houter : ‖outerTransformB T K upper q0 R0 q Q p y w uK1 -
        outerTransformB T n upper q0 R0 q Q p y w uN1‖ ≤
        Lo * ‖uK1 - uN1‖ + gapCoeff * ratio := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hLipO hgapO)
    have htri : ‖dummyEndpointValue T K upper R q Q y uK w -
        dummyEndpointValue T n upper R q Q y uN w‖ ≤
        ‖uK1 - uN1‖ + (Lo * ‖uK1 - uN1‖ + gapCoeff * ratio) := by
      rw [hsub]
      exact (norm_add_le _ _).trans (add_le_add_right houter ‖uK1 - uN1‖)
    have hone : 0 ≤ 1 + Lo := by linarith
    calc ‖dummyEndpointValue T K upper R q Q y uK w -
          dummyEndpointValue T n upper R q Q y uN w‖
        ≤ ‖uK1 - uN1‖ * (1 + Lo) + gapCoeff * ratio := by
            rw [hΔu1] at htri
            have hre : ‖δfun 1‖ + (Lo * ‖δfun 1‖ + gapCoeff * ratio) =
                ‖δfun 1‖ * (1 + Lo) + gapCoeff * ratio := by ring
            rw [← hΔu1, hre] at htri
            exact htri
      _ ≤ ((initCoeff + Bcoeff) * ratio * Real.exp Acoeff) * (1 + Lo) + gapCoeff * ratio := by
            have hmul := mul_le_mul_of_nonneg_right (by simpa [hΔu1] using hΔ1r) hone
            exact add_le_add_left hmul (gapCoeff * ratio)
      _ = Ctot * ratio := by
            dsimp [Ctot]
            ring
  have hpow_eq : Ctot * (‖w‖ / r) ^ (n + 1) = Cans * ‖w‖ ^ (n + 1) := by
    dsimp [Cans, ratio]
    rw [div_pow, mul_div_assoc', mul_div_right_comm]
  simpa [ratio, Cans] using hend.trans (le_of_eq hpow_eq)

/-- The Cauchy charge coefficient of order `n` does not depend on the charge budget `K ≥ n`.
Proof sketch ([medium-hard]). Unfold `IsDummyTruncatedFlow` and `dummyEndpointValue` (public; their bodies use the private retained
transformation and drift of `ChargeBaseFlow.lean:766–1180`, which unfold definitionally — restate them as local definitions and prove the
agreement by `rfl`). The retained objects of budgets `K` and `n` differ by monomials `E^m H^{n'}` with `min (a·m, b·n') > n`; in the dummy
variable these carry `P_dummy^{a·m}` (left profiles at endpoints and in the drift, `dummyOuterLeftProfiles`) or `P_dummy^{b·n'}` (right
profiles at the inner endpoint, `dummyInnerRightProfiles`), so they are `O(P_dummy^{n+1})` uniformly on the state ball. Hence: the
initial states (inverse of `u ↦ u + t_in`) agree to order `n` in `P_dummy` (implicit function, `‖∂_u t_in‖ ≤ 1/4`); the trajectories agree to
order `n` (Grönwall for the difference divided by `P_dummy^{n+1}`, which is analytic: both are analytic in `P_dummy` on
`ball 0 (2 min (ρ_K, ρ_n))`, `ρ = dummyRadius`; the drift is Lipschitz, cf. `dummyTruncatedDrift_bound_and_lip_local`,
ChargeBaseFlow.lean:4418, private: restate); the endpoint values agree to order `n`. The Cauchy coefficients at radii `ρ_K`, `ρ_n` are the
Taylor coefficients at `0` (`cauchyTaylorCoeff`, Cauchy's integral formula on the disc where the endpoint value is analytic,
`hasSum_taylorSeries_on_ball`), equal for orders `≤ n`. The cut `max (128 (M+1)^2 + 64) (exp (16 (M+1)/α₀))` (`M := passageMargin`,
`α₀ := additiveBChargeAngle0 Pc`) is the cut of the existence proof (`passagePathThreshold_local`, ChargeBaseFlow.lean:3569, :4869): above it
`passagePath_polygon_and_deriv_local` (:3816) puts the passage path and its endpoint in the parameter domain, so the retained drift and the
final transformation are analytic along it (`truncatedTransform_analytic`, :915; `dummyFastProfiles_bounds_local`, :4242); the core fraction is
at most the room fraction (`additiveBChargeCoreFraction` divides it by a power `≥ 1`), so `boundedBox_radii_bounds_local` applies. The analyticity of the endpoint values on `ball 0 (2ρ)`: `hu` (the flow) and
`dummyFlow_regular` (DummyRegular.lean, the final transformation).
Source: `06-additive.tex:1093–1103,1147–1160`. -/
theorem dummyCoeff_budget
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (hθC : additiveBChargeTheta' θ Pc ≤ C.threshold)
    (hamp : C.amplitude ≤ c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius))
    (hin : C.inputRadius ≤ c' * P.ordinaryRadius)
    (hpar : C.parameterSlack ≤ c' * P.ordinaryRadius)
    (T_cut_dummy : Bool → ℕ → ℝ)
    (u_dummy : Bool → ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ)
    (coeff : Bool → ℕ → ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ)
    (hcoeff_def : ∀ (upper : Bool) (K_budget n : ℕ) (R : ℝ) (q Q : ℂ)
      (y : AdditiveBBoundedPoint S),
      coeff upper K_budget n R q Q y =
        cauchyTaylorCoeff (dummyRadius T K_budget Q)
          (dummyEndpointValue T K_budget upper R q Q y (u_dummy upper K_budget R q Q y)) n)
    (hdummy_flow : ∀ (upper : Bool) (K_budget : ℕ) (q Q : ℂ),
      (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
        (additiveBChargeAngle0 Pc) upper →
      T_cut_dummy upper K_budget < ‖Q‖ →
      ∀ y ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T K_budget upper R q Q y (u_dummy upper K_budget R q Q y)) :
    ∀ (upper : Bool) (K n : ℕ) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S), n ≤ K →
      (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
        (additiveBChargeAngle0 Pc) upper →
      max (T_cut_dummy upper K) (T_cut_dummy upper n) < ‖Q‖ →
      max (128 * (passageMargin (additiveBRoomData S) + 1) ^ 2 + 64)
        (Real.exp (16 * (passageMargin (additiveBRoomData S) + 1) / additiveBChargeAngle0 Pc)) < ‖Q‖ →
      y ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        coeff upper K n R q Q y = coeff upper n n R q Q y := by
  intro upper K n R q Q y hnK hq hmax hcut hy hQR hRQ
  have hTK : T_cut_dummy upper K < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hmax
  have hTn : T_cut_dummy upper n < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hmax
  have hfK := hdummy_flow upper K q Q hq hTK y hy R hQR hRQ
  have hfN := hdummy_flow upper n q Q hq hTn y hy R hQR hRQ
  rw [hcoeff_def, hcoeff_def]
  obtain ⟨Cdiff, δ, hδ, hdiff⟩ :=
    dummyEndpoint_sub_le P hc' hcc Pc upper K n hnK R q Q hq hcut y hy hQR hRQ
      (u_dummy upper K R q Q y) (u_dummy upper n R q Q y) hfK hfN
  exact cauchyTaylorCoeff_eq_of_norm_sub_le (dummyRadius_pos T K Q) (dummyRadius_pos T n Q)
    (dummyEndpoint_differentiableOn P hc' hcc Pc upper K R q Q hq hcut y hy hQR hRQ _ hfK)
    (dummyEndpoint_differentiableOn P hc' hcc Pc upper n R q Q hq hcut y hy hQR hRQ _ hfN)
    n hδ hdiff

end Hilbert16.AdditiveB
