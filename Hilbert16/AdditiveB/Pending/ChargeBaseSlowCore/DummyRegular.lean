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
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Regularity of a dummy-charge flow above the passage cut -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators
open Hilbert16.AdditiveA (additiveInnerRoom)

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

private lemma analyticAt_finset_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert a s ha ih =>
    have ha' : AnalyticAt ℂ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs' : AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact ha'.add hs'

private lemma analyticAt_finset_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert a s ha ih =>
    have ha' : AnalyticAt ℂ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs' : AnalyticAt ℂ (fun y => ∏ i ∈ s, f i y) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha]
    exact ha'.mul hs'

private lemma analyticAt_fastMonomial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {n : ℕ} {g : V → ComplexSpace n} {x : V} (hg : AnalyticAt ℂ g x) (μ : Fin n → ℕ) :
    AnalyticAt ℂ (fun y => fastMonomial (g y) μ) x := by
  unfold fastMonomial
  refine analyticAt_finset_prod Finset.univ fun i _ => ?_
  have hi : AnalyticAt ℂ (fun y => g y i) x :=
    ((ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ).analyticAt (g x)).comp hg
  exact hi.pow (μ i)

private theorem retainedTransform_analytic {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ
      (fun y : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
        retainedTransform T K upper q R y.1 y.2.1 y.2.2)
      {y | y.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q R ∧
        ‖y.2.1‖ < T.fastRadius ∧ ‖y.2.2‖ < T.fastRadius} := by
  intro y hy
  rcases hy with ⟨hx, hE, hH⟩
  let fstL := ContinuousLinearMap.fst ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let sndL := ContinuousLinearMap.snd ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let eL := (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  let hL := (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  have hfst : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.1) y := fstL.analyticAt y
  have he : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.1) y := eL.analyticAt y
  have hh : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.2) y := hL.analyticAt y
  let projLH := fstL.prod hL
  let projLE := fstL.prod eL
  have hsumL : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        ∑ m ∈ dummyLeftIndices S K, T.leftTail true m upper q R z.1 z.2.2 *
          fastMonomial z.2.1 m) y := by
    refine analyticAt_finset_sum _ fun m _ => ?_
    have hLtail := T.left_tail_analytic true m upper q R hq hR (projLH y) ⟨hx, hH⟩
    have htail : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
        ComplexSpace S.left.count × ComplexSpace S.right.count =>
          T.leftTail true m upper q R z.1 z.2.2) y :=
      hLtail.comp (projLH.analyticAt y)
    exact htail.mul (analyticAt_fastMonomial he m)
  have hsumR : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        ∑ n ∈ dummyRightIndices S K, T.rightTail true n upper q R z.1 z.2.1 *
          fastMonomial z.2.2 n) y := by
    refine analyticAt_finset_sum _ fun n _ => ?_
    have hRtail := T.right_tail_analytic true n upper q R hq hR (projLE y) ⟨hx, hE⟩
    have htail : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
        ComplexSpace S.left.count × ComplexSpace S.right.count =>
          T.rightTail true n upper q R z.1 z.2.1) y :=
      hRtail.comp (projLE.analyticAt y)
    exact htail.mul (analyticAt_fastMonomial hh n)
  have hsumLR : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) z.1 *
            fastMonomial z.2.1 m * fastMonomial z.2.2 n) y := by
    refine analyticAt_finset_sum _ fun m _ => analyticAt_finset_sum _ fun n _ => ?_
    have hcoeff : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
        ComplexSpace S.left.count × ComplexSpace S.right.count =>
          T.transformCoefficient upper q R (Fin.append m n) z.1) y :=
      (T.transform_analytic upper q R (Fin.append m n) hq hR y.1 hx).comp hfst
    exact (hcoeff.mul (analyticAt_fastMonomial he m)).mul (analyticAt_fastMonomial hh n)
  unfold retainedTransform
  exact (hsumL.add hsumR).sub hsumLR

private theorem retainedDrift_analytic {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ
      (fun y : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
        retainedDrift T K upper q R y.1 y.2.1 y.2.2)
      {y | y.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q R} := by
  intro y hy
  have hx : y.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R := hy
  let fstL := ContinuousLinearMap.fst ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let sndL := ContinuousLinearMap.snd ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let eL := (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  let hL := (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  have hfst : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.1) y := fstL.analyticAt y
  have he : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.1) y := eL.analyticAt y
  have hh : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.2) y := hL.analyticAt y
  unfold retainedDrift
  refine analyticAt_finset_sum _ fun m _ => analyticAt_finset_sum _ fun n _ => ?_
  have hcoeff : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        T.driftCoefficient upper q R (Fin.append m n) z.1) y :=
    (T.drift_analytic upper q R (Fin.append m n) hq hR y.1 hx).comp hfst
  exact (hcoeff.mul (analyticAt_fastMonomial he m)).mul (analyticAt_fastMonomial hh n)

private lemma continuousOn_driftIntegrand
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool)
    {q Q : ℂ} {R M : ℝ} {y : AdditiveBBoundedPoint S} {u : ℂ → ℝ → ℂ}
    (hpath : ContinuousOn (additiveBPassagePath M q y.1 Q) (Icc (0 : ℝ) 1))
    (hslit : ∀ τ ∈ Icc (0 : ℝ) 1, additiveBPassagePath M q y.1 Q τ ∈ Complex.slitPlane)
    (hderiv : ContinuousOn (additiveBPassagePathDeriv M q y.1 Q) (Icc (0 : ℝ) 1))
    (hu : ContinuousOn (fun pt : ℂ × ℝ => u pt.1 pt.2)
      (Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1))
    (hdom : ∀ pt ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1,
      passagePointB S q Q (additiveBPassagePath M q y.1 Q pt.2) y (u pt.1 pt.2) ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
          upper ‖q‖ (16 * R))
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R) :
    ContinuousOn (fun pt : ℂ × ℝ =>
        additiveBPassagePathDeriv M q y.1 Q pt.2 *
          driftB T K upper ‖q‖ (16 * R) q Q (additiveBPassagePath M q y.1 Q pt.2) y
            pt.1 (u pt.1 pt.2))
      (Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1) := by
  let D := Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1
  let path : ℝ → ℂ := additiveBPassagePath M q y.1 Q
  have hpath_pt : ContinuousOn (fun pt : ℂ × ℝ => path pt.2) D :=
    hpath.comp continuous_snd.continuousOn fun pt hpt => hpt.2
  have hγ : ContinuousOn (fun pt : ℂ × ℝ => passagePointB S q Q (path pt.2) y (u pt.1 pt.2)) D := by
    unfold passagePointB
    exact (continuousOn_const.prodMk (hpath_pt.prodMk continuousOn_const)).prodMk hu
  have hlog_τ : ContinuousOn (fun τ : ℝ => Complex.log (path τ)) (Icc (0 : ℝ) 1) :=
    fun τ hτ => (continuousAt_clog (hslit τ hτ)).comp_continuousWithinAt (hpath τ hτ)
  have hlog : ContinuousOn (fun pt : ℂ × ℝ => Complex.log (path pt.2)) D :=
    hlog_τ.comp continuous_snd.continuousOn fun pt hpt => hpt.2
  have hleft : ContinuousOn
      (fun pt : ℂ × ℝ => outerLeftProfilesB S q (path pt.2) y.2.2.1 pt.1) D := by
    rw [continuousOn_pi]
    intro j
    unfold outerLeftProfilesB
    refine (continuousOn_const.mul ?_).mul (continuous_fst.continuousOn.pow _)
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hlog.sub continuousOn_const))
  have hright : ContinuousOn
      (fun pt : ℂ × ℝ => outerRightProfilesB S Q (path pt.2) y.2.2.2.1) D := by
    rw [continuousOn_pi]
    intro j
    unfold outerRightProfilesB
    refine continuousOn_const.mul ?_
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hlog.sub continuousOn_const))
  have hmonL : ∀ m : Fin S.left.count → ℕ, ContinuousOn
      (fun pt : ℂ × ℝ => fastMonomial (outerLeftProfilesB S q (path pt.2) y.2.2.1 pt.1) m) D := by
    intro m
    unfold fastMonomial
    refine continuousOn_finsetProd Finset.univ fun i _ => ?_
    exact ((continuousOn_pi.mp hleft) i).pow (m i)
  have hmonR : ∀ n : Fin S.right.count → ℕ, ContinuousOn
      (fun pt : ℂ × ℝ => fastMonomial (outerRightProfilesB S Q (path pt.2) y.2.2.2.1) n) D := by
    intro n
    unfold fastMonomial
    refine continuousOn_finsetProd Finset.univ fun i _ => ?_
    exact ((continuousOn_pi.mp hright) i).pow (n i)
  have hdrift : ContinuousOn (fun pt : ℂ × ℝ =>
      driftB T K upper ‖q‖ (16 * R) q Q (path pt.2) y pt.1 (u pt.1 pt.2)) D := by
    unfold driftB retainedDrift
    refine continuousOn_finsetSum (dummyLeftIndices S K) fun m _ => ?_
    refine continuousOn_finsetSum (dummyRightIndices S K) fun n _ => ?_
    have hcoeff : ContinuousOn (fun pt : ℂ × ℝ =>
        T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n)
          (passagePointB S q Q (path pt.2) y (u pt.1 pt.2))) D :=
      (T.drift_analytic upper ‖q‖ (16 * R) (Fin.append m n) hq_th h4qR).continuousOn.comp
        hγ fun pt hpt => hdom pt hpt
    exact (hcoeff.mul (hmonL m)).mul (hmonR n)
  exact (hderiv.comp continuous_snd.continuousOn fun pt hpt => hpt.2).mul hdrift

private lemma driftB_joint_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K : ℕ) {q Q w : ℂ} {R : ℝ}
    {y : AdditiveBBoundedPoint S}
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hQ_pos : 0 < ‖Q‖) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hw : w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper)
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R) :
    AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ =>
        driftB T K upper ‖q‖ (16 * R) q Q w y Pv.1 Pv.2)
      (Set.univ ×ˢ Metric.ball (S.stateCenter : ℂ) T.stateRadius) := by
  intro Pv hPv
  have hv : ‖Pv.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hPv.2
  have hdom := passagePointB_mem_parameterDomain_local P hc' hcc Pc upper hq hqR hQ_pos hR_up hy hw hv
  let arg : ℂ × ℂ →
      AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun z => (passagePointB S q Q w y z.2, outerLeftProfilesB S q w y.2.2.1 z.1,
      outerRightProfilesB S Q w y.2.2.2.1)
  have hpoint : AnalyticAt ℂ (fun z : ℂ × ℂ => passagePointB S q Q w y z.2) Pv := by
    unfold passagePointB
    exact analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt Pv)
  have hleft : AnalyticAt ℂ (fun z : ℂ × ℂ => outerLeftProfilesB S q w y.2.2.1 z.1) Pv := by
    rw [analyticAt_pi_iff]
    intro j
    unfold outerLeftProfilesB
    exact analyticAt_const.mul (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt Pv).pow _)
  have hright : AnalyticAt ℂ (fun _ : ℂ × ℂ => outerRightProfilesB S Q w y.2.2.2.1) Pv :=
    analyticAt_const
  have harg : AnalyticAt ℂ arg Pv := hpoint.prod (hleft.prod hright)
  have hmem : arg Pv ∈ {z : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count |
      z.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper ‖q‖ (16 * R)} := by
    simpa [arg] using hdom
  exact (retainedDrift_analytic T K upper hq_th h4qR (arg Pv) hmem).comp harg

private lemma innerTransformB_joint_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K : ℕ) {q Q : ℂ} {R : ℝ}
    {y : AdditiveBBoundedPoint S}
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hQ_pos : 0 < ‖Q‖) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hq_poly : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper)
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (he : ‖y.2.2.1‖ < T.fastRadius)
    (hH : ∀ z ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q),
      ‖innerRightProfilesB S q Q y.2.2.2.1 z‖ < T.fastRadius) :
    AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ => innerTransformB T K upper ‖q‖ (16 * R) q Q y Pv.1 Pv.2)
      (Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ
        Metric.ball (S.stateCenter : ℂ) T.stateRadius) := by
  intro Pv hPv
  have hv : ‖Pv.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hPv.2
  have hdom :=
    passagePointB_mem_parameterDomain_local P hc' hcc Pc upper hq hqR hQ_pos hR_up hy hq_poly hv
  have hHlt := hH Pv.1 hPv.1
  let arg : ℂ × ℂ →
      AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun z => (passagePointB S q Q q y z.2, y.2.2.1, innerRightProfilesB S q Q y.2.2.2.1 z.1)
  have hpoint : AnalyticAt ℂ (fun z : ℂ × ℂ => passagePointB S q Q q y z.2) Pv := by
    unfold passagePointB
    exact analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt Pv)
  have hH_an : AnalyticAt ℂ (fun z : ℂ × ℂ => innerRightProfilesB S q Q y.2.2.2.1 z.1) Pv := by
    rw [analyticAt_pi_iff]
    intro j
    unfold innerRightProfilesB
    exact analyticAt_const.mul (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt Pv).pow _)
  have harg : AnalyticAt ℂ arg Pv := hpoint.prod (analyticAt_const.prod hH_an)
  have hmem : arg Pv ∈ {z : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count |
      z.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper ‖q‖ (16 * R) ∧ ‖z.2.1‖ < T.fastRadius ∧ ‖z.2.2‖ < T.fastRadius} := by
    refine ⟨?_, he, hHlt⟩
    simpa [arg] using hdom
  exact (retainedTransform_analytic T K upper hq_th h4qR (arg Pv) hmem).comp harg

set_option maxHeartbeats 1600000 in
private lemma outerTransformB_joint_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K : ℕ) {q Q p : ℂ} {R : ℝ}
    {y : AdditiveBBoundedPoint S}
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hQ_pos : 0 < ‖Q‖) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hp : p ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper)
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hE : ∀ z ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q),
      ‖outerLeftProfilesB S q p y.2.2.1 z‖ < T.fastRadius)
    (hRight : ‖outerRightProfilesB S Q p y.2.2.2.1‖ < T.fastRadius) :
    AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ =>
        outerTransformB T K upper ‖q‖ (16 * R) q Q p y Pv.1 Pv.2)
      (Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ
        Metric.ball (S.stateCenter : ℂ) T.stateRadius) := by
  intro Pv hPv
  have hv : ‖Pv.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hPv.2
  have hdom :=
    passagePointB_mem_parameterDomain_local P hc' hcc Pc upper hq hqR hQ_pos hR_up hy hp hv
  have hElt := hE Pv.1 hPv.1
  let arg : ℂ × ℂ →
      AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun z => (passagePointB S q Q p y z.2, outerLeftProfilesB S q p y.2.2.1 z.1,
      outerRightProfilesB S Q p y.2.2.2.1)
  have hpoint : AnalyticAt ℂ (fun z : ℂ × ℂ => passagePointB S q Q p y z.2) Pv := by
    unfold passagePointB
    exact analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt Pv)
  have hE_an : AnalyticAt ℂ (fun z : ℂ × ℂ => outerLeftProfilesB S q p y.2.2.1 z.1) Pv := by
    rw [analyticAt_pi_iff]
    intro j
    unfold outerLeftProfilesB
    exact analyticAt_const.mul (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt Pv).pow _)
  have harg : AnalyticAt ℂ arg Pv := hpoint.prod (hE_an.prod analyticAt_const)
  have hmem : arg Pv ∈ {z : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count |
      z.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper ‖q‖ (16 * R) ∧ ‖z.2.1‖ < T.fastRadius ∧ ‖z.2.2‖ < T.fastRadius} := by
    refine ⟨?_, hElt, hRight⟩
    simpa [arg] using hdom
  exact (retainedTransform_analytic T K upper hq_th h4qR (arg Pv) hmem).comp harg

set_option maxHeartbeats 1600000 in
private lemma outerTransformB_along_flow_analytic
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool)
    {q Q p : ℂ} {R : ℝ} {y : AdditiveBBoundedPoint S} {u : ℂ → ℝ → ℂ}
    (hu_an : AnalyticOnNhd ℂ (fun z => u z 1) (Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q)))
    (hu_bd : ∀ z ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q),
      ‖u z 1 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2)
    (houter : AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ =>
        outerTransformB T K upper ‖q‖ (16 * R) q Q p y Pv.1 Pv.2)
      (Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ
        Metric.ball (S.stateCenter : ℂ) T.stateRadius)) :
    AnalyticOnNhd ℂ (fun z => outerTransformB T K upper ‖q‖ (16 * R) q Q p y z (u z 1))
      (Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q)) := by
  intro z hz
  have hstate : ‖u z 1 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    linarith [hu_bd z hz, T.stateRadius_positive]
  have hg : AnalyticAt ℂ (fun w => (w, u w 1)) z := analyticAt_id.prod (hu_an z hz)
  have hmem : (z, u z 1) ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ
      Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    refine ⟨hz, ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hstate
  exact (houter (z, u z 1) hmem).comp_of_eq hg rfl

set_option maxHeartbeats 1600000 in
/-- Above the cut of the passage geometry, along any dummy-charge flow the drift integrand is continuous on the dummy disc times
`[0, 1]`, and the final transformation at the outer endpoint is analytic in the dummy charge; the drift at every passage point, the
retained transformation at the inner endpoint and the final transformation are analytic in the dummy charge and the state jointly, for
states in the state room of the residual transformation; the passage path runs from `q` to the outer endpoint with a continuous derivative.
Proof sketch (a public form of steps (c) and (e) of the dummy-flow construction, `ChargeBaseFlow.lean:4846–4990,
11643–11815`, whose lemmas are private there: copy them). Set `M := passageMargin (additiveBRoomData S)`; the core fraction is at most
the room fraction (`additiveBChargeCoreFraction` divides it by a power `≥ 1`), so `boundedBox_radii_bounds_local` (:4738) applies to `y`.
The cut is `passagePathThreshold_local M α₀` (:3569); `passagePath_polygon_and_deriv_local` (:3816) gives the passage path and its
derivative continuous on `[0, 1]`, the path and the outer endpoint `inverseAction (q, y.1, Q)` in the polygon of the moduli
`(‖q‖, 16 R)`, and `passageLateralPoint_mem_parameterDomain_local` (:2677) puts the lateral points with any state within
`T.stateRadius / 2` of the centre in the parameter domain; `dummyFastProfiles_bounds_local` (:4242) keeps the dummy profiles below
`T.fastRadius` on `ball 0 (2 ρ)`. The flow stays within `T.stateRadius / 2` of the centre (`isDummyTruncatedFlow_iff`). (a) `driftB` is a
finite sum of `T.driftCoefficient` (analytic on the parameter domain, `T.drift_analytic`) times monomials in the profiles, which are
continuous in `(w, P)` (`Complex.log` continuous on the slit plane, which contains the path); compose with the continuous `(P, t) ↦ u P t`
and the path. (b) `outerTransformB` at the fixed outer endpoint is a finite sum of `T.transformCoefficient`, `T.leftTail` and `T.rightTail`
(analytic, `transform_analytic`, `left_tail_analytic`, `right_tail_analytic`) times monomials, analytic in `(P, u)`; compose with the analytic
`P ↦ u P 1` (as in `exists_additiveB_dummy_endpoint_extension`, :11648). (c)–(e) The same finite sums with the state `v` free: the
lateral points `passagePointB S q Q p y v` (`p` a passage point, `q` or the outer endpoint) lie in the parameter domain for
`‖v - centre‖ < T.stateRadius` (only the state slot depends on `v`), the dummy profiles stay below `T.fastRadius` on `ball 0 (2ρ)`.
(f) The path facts: `passagePath_polygon_and_deriv_local` (endpoints, continuity of the derivative, `HasDerivWithinAt`).
Source: `06-additive.tex:1102–1125,1147–1160`. -/
theorem dummyFlow_regular
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K : ℕ) {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hcut : max (128 * (passageMargin (additiveBRoomData S) + 1) ^ 2 + 64)
      (Real.exp (16 * (passageMargin (additiveBRoomData S) + 1) / additiveBChargeAngle0 Pc)) < ‖Q‖)
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {R : ℝ} (hR₁ : ‖Q‖ ≤ 4 * 2 * R) (hR₂ : R ≤ 4 * 2 * ‖Q‖)
    {u : ℂ → ℝ → ℂ} (hu : IsDummyTruncatedFlow T K upper R q Q y u) :
    ContinuousOn (fun pt : ℂ × ℝ =>
        additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) q y.1 Q pt.2 *
          driftB T K upper ‖q‖ (16 * R) q Q (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q pt.2) y
            pt.1 (u pt.1 pt.2))
      (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1) ∧
    AnalyticOnNhd ℂ (fun P => outerTransformB T K upper ‖q‖ (16 * R) q Q
        (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y P (u P 1)) (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ =>
        driftB T K upper ‖q‖ (16 * R) q Q (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q τ) y Pv.1 Pv.2)
      (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q) ×ˢ Metric.ball (S.stateCenter : ℂ) T.stateRadius)) ∧
    AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ => innerTransformB T K upper ‖q‖ (16 * R) q Q y Pv.1 Pv.2)
      (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q) ×ˢ Metric.ball (S.stateCenter : ℂ) T.stateRadius) ∧
    AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ => outerTransformB T K upper ‖q‖ (16 * R) q Q
        (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y Pv.1 Pv.2)
      (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q) ×ˢ Metric.ball (S.stateCenter : ℂ) T.stateRadius) ∧
    additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q 0 = q ∧
    additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q 1 = Hilbert16.AdditiveA.inverseAction (q, y.1, Q) ∧
    ContinuousOn (additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) q y.1 Q) (Icc 0 1) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q)
      (additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) q y.1 Q τ) (Icc 0 1) τ := by
  simp_rw [dummyRadius_eq_explicit]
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
    boundedBox_radii_bounds_local P hc' hroom hy
  obtain ⟨hw0, hw1, _, hp_near, hpath_cont, hderiv_cont, hpath⟩ :=
    passagePath_polygon_and_deriv_local T.geometry
      (θ₀ := additiveBChargeTheta0 Pc) (s₀ := additiveBChargeSlope0 S Pc)
      (α₀ := additiveBChargeAngle0 Pc) (M_path := passageMargin (additiveBRoomData S))
      (R := R) (q := q) (Q := Q) (δ := y.1)
      (le_max_left _ _) hM_pos (le_max_right _ _)
      (additiveBChargeAngle0_pos Pc) hα_tilt hα_sm upper hqQ
      (by simpa [passagePathThreshold_local] using hcut) hδ_sm hδ_tilt
      (by linarith : ‖Q‖ ≤ 8 * R)
  have hflow := (isDummyTruncatedFlow_iff T K upper R q Q y u).1 hu
  simp_rw [dummyRadius_eq_explicit] at hflow
  have hq_re_pos : 0 < q.re := by
    have h3 : (3 : ℝ) ≤ additiveBChargeTheta0 Pc := by
      unfold additiveBChargeTheta0
      exact le_max_left _ _
    linarith [h3, hqQ.1]
  have hq_norm_pos : 0 < ‖q‖ := lt_of_lt_of_le hq_re_pos (Complex.re_le_norm q)
  have hQ_pos : 0 < ‖Q‖ := lt_trans (mul_pos (by norm_num : (0 : ℝ) < 3) hq_norm_pos) hqQ.2.1
  have hQR : ‖Q‖ ≤ 8 * R := by linarith
  have hqR : ‖q‖ < 4 * R := by linarith [hqQ.2.1]
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  have hR_up : R ≤ 8 * ‖Q‖ := by linarith
  have hq_th : T.geometry.threshold < ‖q‖ := by
    have hθG : T.geometry.threshold < additiveBChargeTheta0 Pc :=
      lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
        (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
    exact lt_of_lt_of_le (lt_trans hθG hqQ.1) (Complex.re_le_norm q)
  have hq_inner : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper :=
    ⟨hqQ.1, hqQ.2.2.2.1⟩
  have hq3 : 3 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hqQ.1) (Complex.re_le_norm q)
  have hq_poly : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper := by
    have h := (hpath 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [hw0] at h
  let p : ℂ := Hilbert16.AdditiveA.inverseAction (q, y.1, Q)
  have hp_poly : p ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper := by
    have h := (hpath 1 ⟨zero_le_one, le_rfl⟩).1
    rwa [hw1] at h
  have hw_lo : ‖q‖ / 2 ≤ ‖q‖ := half_le_self (norm_nonneg q)
  have hw_hi : ‖q‖ ≤ 2 * ‖Q‖ := by
    have h3q : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
    nlinarith
  obtain ⟨_, _, _, hRight, hprof⟩ :=
    dummyFastProfiles_bounds_local T K hq3 hqQ.2.1 hw_lo hw_hi hp_near he hd hd_out
  have hInnerLt : ∀ z ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q),
      ‖innerRightProfilesB S q Q y.2.2.2.1 z‖ < T.fastRadius := by
    intro z hz
    linarith [(hprof z hz).1, T.fastRadius_positive]
  have hOuterLt : ∀ z ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q),
      ‖outerLeftProfilesB S q p y.2.2.1 z‖ < T.fastRadius := by
    intro z hz
    linarith [(hprof z hz).2.2.2.1, T.fastRadius_positive]
  have hdom : ∀ pt ∈ Metric.ball (0 : ℂ) (2 * explicitDummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1,
      passagePointB S q Q (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q pt.2)
          y (u pt.1 pt.2) ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
          upper ‖q‖ (16 * R) := by
    intro pt hpt
    have hstate : ‖u pt.1 pt.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      linarith [((hflow.2.2 pt.1 hpt.1).2 pt.2 hpt.2).1, T.stateRadius_positive]
    exact passagePointB_mem_parameterDomain_local P hc' hroom Pc upper hq_inner hqR hQ_pos hR_up hy
      (hpath pt.2 hpt.2).1 hstate
  refine ⟨?_, ?_, ?_, ?_, ?_, hw0, hw1, hderiv_cont, ?_⟩
  · exact continuousOn_driftIntegrand T K upper hpath_cont
      (fun τ hτ => (hpath τ hτ).2.1) hderiv_cont hflow.1 hdom hq_th h4qR
  · exact outerTransformB_along_flow_analytic T K upper
      (hflow.2.1 1 ⟨zero_le_one, le_rfl⟩)
      (fun z hz => ((hflow.2.2 z hz).2 1 ⟨zero_le_one, le_rfl⟩).1)
      (outerTransformB_joint_analytic P hc' hroom Pc upper K hq_inner hqR hQ_pos hR_up hy
        hp_poly hq_th h4qR hOuterLt hRight)
  · intro τ hτ
    refine (driftB_joint_analytic P hc' hroom Pc upper K hq_inner hqR hQ_pos hR_up hy
      (hpath τ hτ).1 hq_th h4qR).mono ?_
    intro Pv hPv
    exact ⟨Set.mem_univ _, hPv.2⟩
  · exact innerTransformB_joint_analytic P hc' hroom Pc upper K hq_inner hqR hQ_pos hR_up hy
      hq_poly hq_th h4qR he hInnerLt
  · exact outerTransformB_joint_analytic P hc' hroom Pc upper K hq_inner hqR hQ_pos hR_up hy
      hp_poly hq_th h4qR hOuterLt hRight
  · intro τ hτ
    obtain ⟨_, _, _, _, _, _, hderiv_τ⟩ := hpath τ hτ
    exact hderiv_τ

end Hilbert16.AdditiveB
