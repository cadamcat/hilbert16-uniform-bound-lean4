import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Lateral slow profiles stay in a fixed small box -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `x = (z, w, a)` lie in the parameter domain, so
`q / 2 < ‖z‖ < 2 q`, `z` and `w` lie in the extended standard polygon. From
`G.exponential` and `Complex.abs_exp`, `Re (G.logarithm upper q R y) = Real.log ‖y‖`
on the extended polygon, so `‖exp (r * log w)‖ = ‖w‖ ^ r` and
`‖exp (r * (log w - log z))‖ = (‖w‖ / ‖z‖) ^ r` for real `r`. Elementary
bounds on the standard extended polygon: `‖w‖ < 37 R` (`|re| < 9 R + 1/16`,
`|im| < 27 R + 1/16`) and `‖w‖ > q / 256` (if `|re| ≥ q / 16` this is clear;
otherwise `im > q / 128 - |re| / 16 ≥ q / 256`; the vertex balls have
`‖w‖ > 9 R - 1`). A positive-weight coordinate is
`|a_i R ^ r| (‖w‖ / R) ^ r < ρ 37 ^ r`; a negative-weight one (the last slot has
weight `-1`) is `|a_i| (‖z‖ / ‖w‖) ^ |r| < ρ 512 ^ |r|`. Each is at most
`ρ * lateralProfileGrowth S.slow`; conclude with `pi_norm_lt_iff`. -/
private lemma logarithm_re_eq (G : AdditiveLateralGeometry)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {y : ℂ} (hy : y ∈ G.domain upper q R) :
    (G.logarithm upper q R y).re = Real.log ‖y‖ := by
  have hexp := G.exponential upper q R y hq hR hy
  have hnorm : ‖Complex.exp (G.logarithm upper q R y)‖ = ‖y‖ := by rw [hexp]
  rw [Complex.norm_exp] at hnorm
  rw [← hnorm, Real.log_exp]

private lemma innerRoom_subset_domain (G : AdditiveLateralGeometry)
    {upper : Bool} {q R : ℝ} {z : ℂ} (hz : z ∈ G.innerRoom upper q R) :
    z ∈ G.domain upper q R :=
  Or.inl (Or.inl hz.1)

private lemma rat_cast_mul_re (r : ℚ) (L : ℂ) :
    (((r : ℂ)) * L).re = (r : ℝ) * L.re := by
  have : ((r : ℂ)) = ((r : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, MulZeroClass.zero_mul, sub_zero]

private lemma neg_weight_log_eq {w_norm z_norm r : ℝ}
    (hw : 0 < w_norm) (hz : 0 < z_norm) (hr : r ≤ 0) :
    r * (Real.log w_norm - Real.log z_norm) = Real.log (z_norm / w_norm) * |r| := by
  rw [Real.log_div (ne_of_gt hz) (ne_of_gt hw)]
  have : |r| = -r := abs_of_nonpos hr
  rw [this]
  ring

private lemma pos_weight_rpow_eq {w_norm R r : ℝ}
    (hw : 0 ≤ w_norm) (hR : 0 < R) :
    w_norm ^ r = (w_norm / R) ^ r * R ^ r := by
  rw [Real.div_rpow hw (le_of_lt hR), div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hR r))]

private lemma ratio_z_w_lt {q z_norm w_norm : ℝ}
    (hq : 0 < q) (hz : z_norm < 2 * q) (hw : q / 256 < w_norm) :
    z_norm / w_norm < 512 := by
  have hw0 : 0 < w_norm := by linarith
  rw [div_lt_iff₀ hw0]
  linarith

private lemma ratio_w_R_lt {w_norm R : ℝ}
    (hR : 0 < R) (hw : w_norm < 37 * R) :
    w_norm / R < 37 := by
  rw [div_lt_iff₀ hR]
  linarith

private lemma norm_w_bounds (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {w : ℂ} (hw : w ∈ G.domain upper q R) :
    q / 256 < ‖w‖ ∧ ‖w‖ < 37 * R := by
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq_pos : 0 < q := lt_trans Real.zero_lt_one hq1
  have hR_pos : 0 < R := by linarith
  rcases hG with ⟨hfactor, hslope, htilt, hobstacle, hvertex, -⟩
  change w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∪
    Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius ∪
    Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius at hw
  rw [hfactor, hslope, htilt, hobstacle, hvertex] at hw
  rcases hw with (((hw_poly : w ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper) |
      (hball1 : w ∈ Metric.ball (-(9 * R : ℝ) : ℂ) (1 / 16))) |
      (hball2 : w ∈ Metric.ball ((9 * R : ℝ) : ℂ) (1 / 16)))
  · rcases hw_poly with ⟨hre1, hre2, him, hobst⟩
    have hre1' : -(9 * R) < w.re := by linarith [hre1]
    have hre_abs : |w.re| < 9 * R := abs_lt.mpr ⟨hre1', hre2⟩
    have him_abs : |w.im| < 27 * R := by
      have : 0 ≤ |w.re| := abs_nonneg _
      linarith
    have hnorm_le : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    have hlt_37 : ‖w‖ < 37 * R := by linarith
    have him_le : (if upper then w.im else -w.im) ≤ |w.im| := by
      split_ifs <;> [exact le_abs_self w.im; exact neg_le_abs w.im]
    have hobst' : (1 / 128) * q - (1 / 16) * |w.re| < |w.im| := lt_of_lt_of_le hobst him_le
    by_cases hcase : q / 16 ≤ |w.re|
    · have : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      exact ⟨by linarith, hlt_37⟩
    · have hcase' : |w.re| < q / 16 := not_le.mp hcase
      have : (1 / 16) * |w.re| < q / 256 := by linarith
      have : q / 256 < |w.im| := by linarith
      have : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      exact ⟨by linarith, hlt_37⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hball1
    set c : ℂ := -((9 * R : ℝ) : ℂ)
    have hc_norm : ‖c‖ = 9 * R := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : ‖w‖ ≤ 9 * R + ‖w - c‖ := by
      have := norm_le_insert' w c
      rwa [hc_norm] at this
    have h2 : 9 * R - ‖w - c‖ ≤ ‖w‖ := by
      have h_add : c = (c - w) + w := by ring
      have h_le : ‖c‖ ≤ ‖w - c‖ + ‖w‖ := by
        nth_rewrite 1 [h_add]
        have := norm_add_le (c - w) w
        rwa [norm_sub_rev] at this
      rw [hc_norm] at h_le
      linarith
    refine ⟨by linarith [hq1, hR, hball1], by linarith [hq1, hR, hball1]⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hball2
    set c : ℂ := ((9 * R : ℝ) : ℂ)
    have hc_norm : ‖c‖ = 9 * R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : ‖w‖ ≤ 9 * R + ‖w - c‖ := by
      have := norm_le_insert' w c
      rwa [hc_norm] at this
    have h2 : 9 * R - ‖w - c‖ ≤ ‖w‖ := by
      have h_add : c = (c - w) + w := by ring
      have h_le : ‖c‖ ≤ ‖w - c‖ + ‖w‖ := by
        nth_rewrite 1 [h_add]
        have := norm_add_le (c - w) w
        rwa [norm_sub_rev] at this
      rw [hc_norm] at h_le
      linarith
    refine ⟨by linarith [hq1, hR, hball2], by linarith [hq1, hR, hball2]⟩

/-- With amplitudes below the fixed growth bound, all lateral profiles stay in
the field's profile box and in the quarter disk.
Source: `06-additive.tex:43–49,206–213`. -/
theorem lateral_profile_room (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (profileRadius parameterRadius : ℝ)
    (hprofile : 0 < profileRadius)
    (hgrowth : profileRadius * lateralProfileGrowth S.slow < min S.profileRadius (1 / 4)) :
    LateralProfileRoom S G profileRadius parameterRadius := by
  intro upper q R x hq hR hx
  rcases hx with ⟨hz, hw, ha⟩
  rcases norm_w_bounds G hG hq hR hw with ⟨hw_gt, hw_lt⟩
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq_pos : 0 < q := lt_trans Real.zero_lt_one hq1
  have hR_pos : 0 < R := by linarith
  have hw_pos : 0 < ‖x.2.1‖ := by linarith [hw_gt, hq_pos]
  have hz_pos : 0 < ‖x.1‖ := by linarith [hz.2.1, hq_pos]
  have hz_dom : x.1 ∈ G.domain upper q R := innerRoom_subset_domain G hz
  have hmin_pos : 0 < min S.profileRadius (1 / 4) := lt_min S.profileRadius_positive (by norm_num)
  rw [pi_norm_lt_iff hmin_pos]
  intro i
  set a_i := x.2.2 (Fin.castAdd S.ordinaryDimension i)
  set r := additiveSlowWeight S.slow i
  set w := x.2.1
  set z := x.1
  have ha_coord := norm_le_pi_norm
    (fun j : Fin (S.slow.count + 1) => x.2.2 (Fin.castAdd S.ordinaryDimension j) *
      (if 0 < additiveSlowWeight S.slow j then
        (Real.rpow R (additiveSlowWeight S.slow j : ℝ) : ℂ) else 1)) i
  have ha_i : ‖a_i * (if 0 < r then (Real.rpow R (r : ℝ) : ℂ) else 1)‖ < profileRadius :=
    lt_of_le_of_lt ha_coord ha.1
  have hcoord_lt : ‖lateralSlowProfiles G S.slow upper q R x i‖ <
      profileRadius * Real.rpow 512 |(r : ℝ)| := by
    change ‖a_i * Complex.exp ((r : ℂ) *
      (if 0 < r then G.logarithm upper q R w else G.logarithm upper q R w - G.logarithm upper q R z))‖ <
      profileRadius * Real.rpow 512 |(r : ℝ)|
    rw [norm_mul, Complex.norm_exp, rat_cast_mul_re]
    by_cases ha0 : a_i = 0
    · simp only [ha0, norm_zero, MulZeroClass.zero_mul]
      have h512_pos : 0 < Real.rpow 512 |(r : ℝ)| := Real.rpow_pos_of_pos (by norm_num) _
      exact mul_pos hprofile h512_pos
    · have ha_i_pos : 0 < ‖a_i‖ := norm_pos_iff.mpr ha0
      by_cases hr : 0 < r
      · rw [if_pos hr]
        have hlog_w : (G.logarithm upper q R w).re = Real.log ‖w‖ := logarithm_re_eq G hq hR hw
        rw [hlog_w, mul_comm (r : ℝ)]
        have hrpow_w : Real.exp (Real.log ‖w‖ * (r : ℝ)) = ‖w‖ ^ (r : ℝ) := by
          rw [Real.rpow_def_of_pos hw_pos]
        rw [hrpow_w]
        rw [if_pos hr] at ha_i
        rw [norm_mul] at ha_i
        have hRr_pos : 0 < Real.rpow R (r : ℝ) := Real.rpow_pos_of_pos hR_pos (r : ℝ)
        have hRr_norm : ‖(Real.rpow R (r : ℝ) : ℂ)‖ = Real.rpow R (r : ℝ) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRr_pos]
        rw [hRr_norm] at ha_i
        have hw_rpow_split : ‖w‖ ^ (r : ℝ) = (‖w‖ / R) ^ (r : ℝ) * R ^ (r : ℝ) :=
          pos_weight_rpow_eq (le_of_lt hw_pos) hR_pos
        rw [hw_rpow_split]
        have hr_pos_real : 0 < (r : ℝ) := by exact_mod_cast hr
        have hwR_lt : ‖w‖ / R < 37 := ratio_w_R_lt hR_pos hw_lt
        have hwR_pos : 0 ≤ ‖w‖ / R := by positivity
        have hrpow_lt37 : (‖w‖ / R) ^ (r : ℝ) < (37 : ℝ) ^ (r : ℝ) :=
          Real.rpow_lt_rpow hwR_pos hwR_lt hr_pos_real
        have hrpow_le512 : (37 : ℝ) ^ (r : ℝ) ≤ (512 : ℝ) ^ (r : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (le_of_lt hr_pos_real)
        have hr_abs : (r : ℝ) = |(r : ℝ)| := (abs_of_pos hr_pos_real).symm
        have hrpow_lt512 : (‖w‖ / R) ^ (r : ℝ) < (512 : ℝ) ^ |(r : ℝ)| := by
          rw [← hr_abs]
          exact lt_of_lt_of_le hrpow_lt37 hrpow_le512
        have hprod : ‖a_i‖ * ((‖w‖ / R) ^ (r : ℝ) * R ^ (r : ℝ)) =
            (‖a_i‖ * R ^ (r : ℝ)) * (‖w‖ / R) ^ (r : ℝ) := by ring
        rw [hprod]
        have h_pos_factor : 0 < ‖a_i‖ * R ^ (r : ℝ) := mul_pos ha_i_pos hRr_pos
        have hstep1 : (‖a_i‖ * R ^ (r : ℝ)) * (‖w‖ / R) ^ (r : ℝ) <
            (‖a_i‖ * R ^ (r : ℝ)) * (512 : ℝ) ^ |(r : ℝ)| :=
          mul_lt_mul_of_pos_left hrpow_lt512 h_pos_factor
        have h512_pos : 0 < Real.rpow 512 |(r : ℝ)| := Real.rpow_pos_of_pos (by norm_num) _
        have hstep2 : (‖a_i‖ * R ^ (r : ℝ)) * (512 : ℝ) ^ |(r : ℝ)| <
            profileRadius * (512 : ℝ) ^ |(r : ℝ)| :=
          mul_lt_mul_of_pos_right ha_i h512_pos
        exact lt_trans hstep1 hstep2
      · rw [if_neg hr]
        have hr_le : r ≤ 0 := not_lt.mp hr
        have hr_le_real : (r : ℝ) ≤ 0 := by exact_mod_cast hr_le
        rw [Complex.sub_re]
        have hlog_w : (G.logarithm upper q R w).re = Real.log ‖w‖ := logarithm_re_eq G hq hR hw
        have hlog_z : (G.logarithm upper q R z).re = Real.log ‖z‖ := logarithm_re_eq G hq hR hz_dom
        rw [hlog_w, hlog_z]
        rw [neg_weight_log_eq hw_pos hz_pos hr_le_real]
        have hzw_pos : 0 < ‖z‖ / ‖w‖ := div_pos hz_pos hw_pos
        have hrpow_zw : Real.exp (Real.log (‖z‖ / ‖w‖) * |(r : ℝ)|) = (‖z‖ / ‖w‖) ^ |(r : ℝ)| := by
          rw [Real.rpow_def_of_pos hzw_pos]
        rw [hrpow_zw]
        rw [if_neg hr] at ha_i
        rw [mul_one] at ha_i
        have hzw_lt : ‖z‖ / ‖w‖ < 512 := ratio_z_w_lt hq_pos hz.2.2 hw_gt
        have hr_abs_nonneg : 0 ≤ |(r : ℝ)| := abs_nonneg _
        have hrpow_le : (‖z‖ / ‖w‖) ^ |(r : ℝ)| ≤ (512 : ℝ) ^ |(r : ℝ)| :=
          Real.rpow_le_rpow (le_of_lt hzw_pos) (le_of_lt hzw_lt) hr_abs_nonneg
        have hstep1 : ‖a_i‖ * (‖z‖ / ‖w‖) ^ |(r : ℝ)| ≤ ‖a_i‖ * (512 : ℝ) ^ |(r : ℝ)| :=
          mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
        have h512_pos : 0 < Real.rpow 512 |(r : ℝ)| := Real.rpow_pos_of_pos (by norm_num) _
        have hstep2 : ‖a_i‖ * (512 : ℝ) ^ |(r : ℝ)| < profileRadius * (512 : ℝ) ^ |(r : ℝ)| :=
          mul_lt_mul_of_pos_right ha_i h512_pos
        exact lt_of_le_of_lt hstep1 hstep2
  have hsum : Real.rpow 512 |(r : ℝ)| ≤ lateralProfileGrowth S.slow := by
    exact Finset.single_le_sum
      (f := fun j : Fin (S.slow.count + 1) => Real.rpow 512 |(additiveSlowWeight S.slow j : ℝ)|)
      (s := Finset.univ)
      (fun j _ => Real.rpow_nonneg (by norm_num) _)
      (Finset.mem_univ i)
  have hbound : profileRadius * Real.rpow 512 |(r : ℝ)| ≤
      profileRadius * lateralProfileGrowth S.slow :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hprofile)
  have hfinal := lt_of_lt_of_le hcoord_lt hbound
  exact lt_trans hfinal hgrowth

end Hilbert16.AdditiveA
