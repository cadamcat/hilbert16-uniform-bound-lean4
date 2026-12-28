import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# One derivative of a charge description

The building blocks of the word-jet descriptions: kernel pieces (one prefactor of one charge of a
description, with all its fields) and their operations (sums, restriction, scaling, the Cauchy
derivatives in the inner clock, the bounded arguments and the small arguments), the derivative of
the charge sums, and one derivative step `additiveChargeDescription_derivStep` with the restriction
`chargeDescription_mono`. The declarations are in the namespace `WordJets`. Source: `06-additive.tex:1197–1208`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

/-- Parametric clock room with ratio condition `ratio * ‖q‖ < ‖Q‖`: coincides with
`additiveWideClockRoom` at `ratio = 3` and `additiveAClockRoom` at `ratio = 4`. -/
def ratioClockRoom (ratio threshold slope angle : ℝ) (upper : Bool) : Set (ℂ × ℂ) :=
  {p | threshold < p.1.re ∧ ratio * ‖p.1‖ < ‖p.2‖ ∧ slope * Real.log ‖p.2‖ < (p.2 - p.1).re ∧
    -(angle * p.1.re) < (if upper then p.1.im else -p.1.im) ∧
    -(angle * p.2.re) < (if upper then p.2.im else -p.2.im)}

lemma ratioClockRoom_three (threshold slope angle : ℝ) (upper : Bool) :
    ratioClockRoom 3 threshold slope angle upper =
      additiveWideClockRoom threshold slope angle upper := rfl

lemma ratioClockRoom_four (threshold slope angle : ℝ) (upper : Bool) :
    ratioClockRoom 4 threshold slope angle upper =
      additiveAClockRoom threshold slope angle upper := rfl

lemma mem_slitPlane_of_sector {α : ℝ} (hα : 0 < α) {upper : Bool} {z : ℂ}
    (hz : -(α * z.re) < (if upper then z.im else -z.im)) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  rcases h with ⟨hre, him⟩
  have hzero : (if upper then z.im else -z.im) = 0 := by cases upper <;> simp [him]
  have hmul : α * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le hre
  linarith

lemma mem_slitPlane_of_innerRoom {θ α : ℝ} (hθ : 0 < θ) {upper : Bool} {q : ℂ}
    (hq : q ∈ additiveInnerRoom θ α upper) : q ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact Or.inl (lt_trans hθ hq.1)

lemma mem_slitPlane_of_ratioClockRoom {ratio θ s α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {upper : Bool} {p : ℂ × ℂ} (hp : p ∈ ratioClockRoom ratio θ s α upper) :
    p.1 ∈ Complex.slitPlane ∧ p.2 ∈ Complex.slitPlane :=
  ⟨by rw [Complex.mem_slitPlane_iff]; exact Or.inl (lt_trans hθ hp.1),
   mem_slitPlane_of_sector hα hp.2.2.2.2⟩

lemma isOpen_additiveInnerRoom (θ α : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom θ α upper) := by
  refine (isOpen_lt continuous_const Complex.continuous_re).inter ?_
  refine isOpen_lt (continuous_const.mul Complex.continuous_re).neg ?_
  cases upper with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Complex.continuous_im.neg
  | true =>
    simp only [ite_true]
    exact Complex.continuous_im

lemma innerRoom_ball_subset {θ₁ α₁ θ₂ α₂ s₁ s₂ : ℝ} (hθ₁ : 1 ≤ θ₁) (hθ : θ₁ < θ₂)
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hs₂ : 1 ≤ s₂) (hs : s₂ < s₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (upper : Bool) (R : ℝ) {q : ℂ},
      q ∈ additiveInnerRoom θ₂ α₂ upper → ‖q‖ < s₂ * R →
        ∀ q' ∈ Metric.ball q δ, q' ∈ additiveInnerRoom θ₁ α₁ upper ∧ ‖q'‖ < s₁ * R := by
  have hα₁ : 0 < α₁ := lt_trans hα₂ hα
  have h1α₁ : 0 < 1 + α₁ := by linarith
  have hs₂0 : 0 < s₂ := by linarith
  let δ := min ((θ₂ - θ₁) / 2) (min ((α₁ - α₂) / (2 * (1 + α₁))) ((s₁ - s₂) / (2 * s₂)))
  have hδ : 0 < δ := by
    refine lt_min (by linarith) (lt_min ?_ ?_)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  refine ⟨δ, hδ, fun upper R q hq hqR q' hq' => ?_⟩
  have hdist : ‖q' - q‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hq'
  have hδ₁ : δ ≤ (θ₂ - θ₁) / 2 := min_le_left _ _
  have hδ₂ : δ ≤ (α₁ - α₂) / (2 * (1 + α₁)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₃ : δ ≤ (s₁ - s₂) / (2 * s₂) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hre_diff : |q'.re - q.re| ≤ ‖q' - q‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have him_diff : |q'.im - q.im| ≤ ‖q' - q‖ := by
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hq're : θ₁ < q'.re := by
    have := (abs_le.mp hre_diff).1
    linarith [hq.1]
  have hq're1 : 1 < q'.re := lt_of_le_of_lt hθ₁ hq're
  have hqre_le : q.re < q'.re + δ := by
    have := (abs_le.mp hre_diff).1
    linarith
  refine ⟨⟨hq're, ?_⟩, ?_⟩
  · have hstep1 : (1 + α₂) * δ ≤ (α₁ - α₂) / 2 := by
      calc (1 + α₂) * δ
          ≤ (1 + α₁) * ((α₁ - α₂) / (2 * (1 + α₁))) :=
            mul_le_mul (by linarith) hδ₂ hδ.le h1α₁.le
        _ = (α₁ - α₂) / 2 := by field_simp [h1α₁.ne']
    have hstep2 : (α₁ - α₂) / 2 < (α₁ - α₂) * q'.re := by
      calc (α₁ - α₂) / 2 < (α₁ - α₂) * 1 := by linarith
        _ < (α₁ - α₂) * q'.re := mul_lt_mul_of_pos_left hq're1 (by linarith)
    have hsec := hq.2
    cases upper with
    | true =>
      simp only [ite_true] at hsec ⊢
      have him_low := (abs_le.mp him_diff).1
      have hα₂q : α₂ * q.re < α₂ * (q'.re + δ) := mul_lt_mul_of_pos_left hqre_le hα₂
      linarith
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hsec ⊢
      have him_up := (abs_le.mp him_diff).2
      have hα₂q : α₂ * q.re < α₂ * (q'.re + δ) := mul_lt_mul_of_pos_left hqre_le hα₂
      linarith
  · have hqn1 : 1 < ‖q‖ := lt_of_lt_of_le (by linarith [hq.1]) (Complex.re_le_norm q)
    have hR_gt : 1 / s₂ < R := by
      rw [div_lt_iff₀ hs₂0]; linarith
    have hδR : δ < ((s₁ - s₂) / 2) * R := by
      calc δ ≤ (s₁ - s₂) / (2 * s₂) := hδ₃
        _ = ((s₁ - s₂) / 2) * (1 / s₂) := by ring
        _ < ((s₁ - s₂) / 2) * R := mul_lt_mul_of_pos_left hR_gt (by linarith)
    have hq'n : ‖q'‖ ≤ ‖q‖ + ‖q' - q‖ := by
      have := norm_le_norm_add_norm_sub' q' q; linarith
    linarith

lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  let y := Real.sqrt x
  have hy0 : 0 < y := Real.sqrt_pos.mpr hx
  have hsq : y ^ 2 = x := Real.sq_sqrt hx.le
  calc Real.log x = Real.log (y ^ 2) := by rw [hsq]
    _ = 2 * Real.log y := by rw [Real.log_pow, Nat.cast_two]
    _ ≤ 2 * y := by linarith [Real.log_le_sub_one_of_pos hy0]

lemma ratioClockRoom_ball_subset {r₁ θ₁ s₁ α₁ r₂ θ₂ s₂ α₂ : ℝ} (hr₁ : 3 ≤ r₁)
    (hr : r₁ < r₂) (hθ₁ : 1 ≤ θ₁) (hθ : θ₁ < θ₂) (hs : s₁ < s₂) (hα₂ : 0 < α₂) (hα : α₂ < α₁) :
    ∃ δ T₀ : ℝ, 0 < δ ∧ 0 ≤ T₀ ∧ ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom r₂ θ₂ s₂ α₂ upper → T₀ < ‖Q‖ →
        ∀ p' ∈ Metric.ball (q, Q) δ, p' ∈ ratioClockRoom r₁ θ₁ s₁ α₁ upper := by
  have hα₁ : 0 < α₁ := lt_trans hα₂ hα
  have h1α₁ : 0 < 1 + α₁ := by linarith
  have hr₁1 : 0 < r₁ + 1 := by linarith
  have hμ : 0 < s₂ - s₁ := sub_pos.mpr hs
  let δ := min (min ((θ₂ - θ₁) / 2) ((α₁ - α₂) / (2 * (1 + α₁))))
    (min ((r₂ - r₁) / (2 * (r₁ + 1))) (1 / 4))
  have hδ : 0 < δ := by
    refine lt_min (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
      (lt_min (div_pos (by linarith) (by linarith)) (by norm_num))
  have hδ_θ : δ ≤ (θ₂ - θ₁) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_α : δ ≤ (α₁ - α₂) / (2 * (1 + α₁)) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_r : δ ≤ (r₂ - r₁) / (2 * (r₁ + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_q : δ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  let K_sec := 8 * (1 + α₁) * (1 + |s₂|) + 4 * α₂ + 16
  let T₀ := max (Real.exp (4 / (s₂ - s₁) + 2)) (max (4 * |s₁| + 8) (K_sec ^ 2))
  have hT₀ : 0 ≤ T₀ := le_trans (Real.exp_pos _).le (le_max_left _ _)
  refine ⟨δ, T₀, hδ, hT₀, fun upper q Q hqQ hQT p' hp' => ?_⟩
  rcases hqQ with ⟨hq_re, hratio, hslope, hq_sec, hQ_sec⟩
  rw [Metric.mem_ball, dist_eq_norm] at hp'
  have hdq : ‖p'.1 - q‖ < δ := lt_of_le_of_lt (norm_fst_le (p' - (q, Q))) hp'
  have hdQ : ‖p'.2 - Q‖ < δ := lt_of_le_of_lt (norm_snd_le (p' - (q, Q))) hp'
  have hQT_exp : Real.exp (4 / (s₂ - s₁) + 2) < ‖Q‖ :=
    lt_of_le_of_lt (le_max_left _ _) hQT
  have hQT_s₁ : 4 * |s₁| + 8 < ‖Q‖ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQT
  have hQT_K : K_sec ^ 2 < ‖Q‖ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQT
  have hQ_gt8 : 8 < ‖Q‖ := by have := abs_nonneg s₁; linarith
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hlogQ_gt : 4 / (s₂ - s₁) + 2 < Real.log ‖Q‖ := by
    rw [← Real.log_exp (4 / (s₂ - s₁) + 2)]
    exact Real.log_lt_log (Real.exp_pos _) hQT_exp
  have hμ_log : 4 < (s₂ - s₁) * Real.log ‖Q‖ := by
    have hpos_div : 0 < 4 / (s₂ - s₁) := div_pos (by norm_num) hμ
    have hmul := mul_lt_mul_of_pos_left hlogQ_gt hμ
    have h4 : (s₂ - s₁) * (4 / (s₂ - s₁)) = 4 := mul_div_cancel₀ 4 hμ.ne'
    linarith
  have hqre_diff : |p'.1.re - q.re| ≤ ‖p'.1 - q‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hqim_diff : |p'.1.im - q.im| ≤ ‖p'.1 - q‖ := by
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hQre_diff : |p'.2.re - Q.re| ≤ ‖p'.2 - Q‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hQim_diff : |p'.2.im - Q.im| ≤ ‖p'.2 - Q‖ := by
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hp'1_re : θ₁ < p'.1.re := by
    have := (abs_le.mp hqre_diff).1; linarith
  have hq_norm_gt1 : 1 < ‖q‖ := lt_of_lt_of_le (by linarith) (Complex.re_le_norm q)
  have hp'1_norm : ‖p'.1‖ ≤ ‖q‖ + δ := by
    have := norm_le_norm_add_norm_sub' p'.1 q; linarith
  have hp'2_norm_low : ‖Q‖ - δ ≤ ‖p'.2‖ := by
    have := norm_sub_norm_le Q p'.2; rw [norm_sub_rev] at this; linarith
  have hp'2_norm_up : ‖p'.2‖ ≤ ‖Q‖ + δ := by
    have := norm_le_norm_add_norm_sub' p'.2 Q; linarith
  have hp'2_pos : 0 < ‖p'.2‖ := by linarith
  have hα_step : (1 + α₂) * δ ≤ (α₁ - α₂) / 2 := by
    calc (1 + α₂) * δ
        ≤ (1 + α₁) * ((α₁ - α₂) / (2 * (1 + α₁))) :=
          mul_le_mul (by linarith) hδ_α hδ.le h1α₁.le
      _ = (α₁ - α₂) / 2 := by field_simp [h1α₁.ne']
  refine ⟨hp'1_re, ?_, ?_, ?_, ?_⟩
  · have hr_step : (r₁ + 1) * δ ≤ (r₂ - r₁) / 2 := by
      calc (r₁ + 1) * δ
          ≤ (r₁ + 1) * ((r₂ - r₁) / (2 * (r₁ + 1))) :=
            mul_le_mul_of_nonneg_left hδ_r hr₁1.le
        _ = (r₂ - r₁) / 2 := by field_simp [hr₁1.ne']
    have hr_q : (r₂ - r₁) / 2 < (r₂ - r₁) * ‖q‖ := by
      calc (r₂ - r₁) / 2 < (r₂ - r₁) * 1 := by linarith
        _ < (r₂ - r₁) * ‖q‖ := mul_lt_mul_of_pos_left hq_norm_gt1 (by linarith)
    have hr₁_mul : r₁ * ‖p'.1‖ ≤ r₁ * ‖q‖ + r₁ * δ := by
      have := mul_le_mul_of_nonneg_left hp'1_norm (by linarith : 0 ≤ r₁); linarith
    linarith
  · have hQ_sub_pos : 0 < ‖Q‖ - δ := by linarith
    have hlog_upper : Real.log ‖p'.2‖ - Real.log ‖Q‖ ≤ δ / (‖Q‖ - δ) := by
      rw [← Real.log_div hp'2_pos.ne' hQ_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hp'2_pos hQ_pos)
      have hdiv : ‖p'.2‖ / ‖Q‖ - 1 ≤ δ / (‖Q‖ - δ) := by
        rw [div_sub_one hQ_pos.ne']
        calc (‖p'.2‖ - ‖Q‖) / ‖Q‖ ≤ δ / ‖Q‖ :=
              div_le_div_of_nonneg_right (by linarith) hQ_pos.le
          _ ≤ δ / (‖Q‖ - δ) := div_le_div_of_nonneg_left hδ.le hQ_sub_pos (by linarith)
      linarith
    have hlog_lower : Real.log ‖Q‖ - Real.log ‖p'.2‖ ≤ δ / (‖Q‖ - δ) := by
      rw [← Real.log_div hQ_pos.ne' hp'2_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hQ_pos hp'2_pos)
      have hdiv : ‖Q‖ / ‖p'.2‖ - 1 ≤ δ / (‖Q‖ - δ) := by
        rw [div_sub_one hp'2_pos.ne']
        calc (‖Q‖ - ‖p'.2‖) / ‖p'.2‖ ≤ δ / ‖p'.2‖ :=
              div_le_div_of_nonneg_right (by linarith) hp'2_pos.le
          _ ≤ δ / (‖Q‖ - δ) := div_le_div_of_nonneg_left hδ.le hQ_sub_pos hp'2_norm_low
      linarith
    have hlog_abs : |Real.log ‖p'.2‖ - Real.log ‖Q‖| ≤ δ / (‖Q‖ - δ) :=
      abs_sub_le_iff.mpr ⟨hlog_upper, hlog_lower⟩
    have hs₁_diff : |s₁ * (Real.log ‖p'.2‖ - Real.log ‖Q‖)| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |s₁| * |Real.log ‖p'.2‖ - Real.log ‖Q‖|
          ≤ |s₁| * (δ / (‖Q‖ - δ)) := mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg s₁)
        _ ≤ |s₁| * ((1 / 4) / (4 * |s₁| + 4)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s₁)
            calc δ / (‖Q‖ - δ) ≤ (1 / 4) / (‖Q‖ - δ) :=
                  div_le_div_of_nonneg_right hδ_q hQ_sub_pos.le
              _ ≤ (1 / 4) / (4 * |s₁| + 4) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ ≤ 1 / 4 := by
            have hden : 0 < 4 * |s₁| + 4 := by positivity
            rw [← mul_div_assoc, div_le_iff₀ hden]
            linarith [abs_nonneg s₁]
    have hs₁_le : s₁ * Real.log ‖p'.2‖ ≤ s₁ * Real.log ‖Q‖ + 1 / 4 := by
      have := (abs_le.mp hs₁_diff).2; linarith
    have hs₂_eq : s₂ * Real.log ‖Q‖ = s₁ * Real.log ‖Q‖ + (s₂ - s₁) * Real.log ‖Q‖ := by ring
    have hre1_up := (abs_le.mp hqre_diff).2
    have hre2_low := (abs_le.mp hQre_diff).1
    rw [Complex.sub_re] at hslope ⊢
    linarith
  · have hp'1_re1 : 1 < p'.1.re := lt_of_le_of_lt hθ₁ hp'1_re
    have hstep2 : (α₁ - α₂) / 2 < (α₁ - α₂) * p'.1.re := by
      calc (α₁ - α₂) / 2 < (α₁ - α₂) * 1 := by linarith
        _ < (α₁ - α₂) * p'.1.re := mul_lt_mul_of_pos_left hp'1_re1 (by linarith)
    have hqre_le : q.re < p'.1.re + δ := by
      have := (abs_le.mp hqre_diff).1; linarith
    cases upper with
    | true =>
      simp only [ite_true] at hq_sec ⊢
      have him_low := (abs_le.mp hqim_diff).1
      have hα₂q : α₂ * q.re < α₂ * (p'.1.re + δ) := mul_lt_mul_of_pos_left hqre_le hα₂
      linarith
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hq_sec ⊢
      have him_up := (abs_le.mp hqim_diff).2
      have hα₂q : α₂ * q.re < α₂ * (p'.1.re + δ) := mul_lt_mul_of_pos_left hqre_le hα₂
      linarith
  · by_cases hQre1 : 1 ≤ Q.re
    · have hp'2_re_half : 1 / 2 < p'.2.re := by
        have := (abs_le.mp hQre_diff).1; linarith
      have hstep_Q : (1 + α₂) * δ < (α₁ - α₂) * p'.2.re := by
        calc (1 + α₂) * δ ≤ (α₁ - α₂) / 2 := hα_step
          _ = (α₁ - α₂) * (1 / 2) := by ring
          _ < (α₁ - α₂) * p'.2.re := mul_lt_mul_of_pos_left hp'2_re_half (by linarith)
      have hQre_le : Q.re < p'.2.re + δ := by
        have := (abs_le.mp hQre_diff).1; linarith
      cases upper with
      | true =>
        simp only [ite_true] at hQ_sec ⊢
        have him_low := (abs_le.mp hQim_diff).1
        have hα₂Q : α₂ * Q.re < α₂ * (p'.2.re + δ) := mul_lt_mul_of_pos_left hQre_le hα₂
        linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hQ_sec ⊢
        have him_up := (abs_le.mp hQim_diff).2
        have hα₂Q : α₂ * Q.re < α₂ * (p'.2.re + δ) := mul_lt_mul_of_pos_left hQre_le hα₂
        linarith
    · push Not at hQre1
      have hK16 : 16 < K_sec := by
        have h1 : 0 ≤ 8 * (1 + α₁) * (1 + |s₂|) := mul_nonneg (by positivity) (by positivity)
        linarith only [h1, hα₂]
      have hK_pos : 0 < K_sec := by linarith only [hK16]
      have hsqrtQ_gt : K_sec < Real.sqrt ‖Q‖ := by
        by_contra hle
        have hnn : 0 ≤ Real.sqrt ‖Q‖ := Real.sqrt_nonneg ‖Q‖
        have hsq : Real.sqrt ‖Q‖ ^ 2 ≤ K_sec ^ 2 :=
          sq_le_sq' (by linarith only [hnn, hK_pos]) (le_of_not_gt hle)
        rw [Real.sq_sqrt hQ_pos.le] at hsq
        linarith only [hsq, hQT_K]
      have hlogQ_pos : 0 < Real.log ‖Q‖ := Real.log_pos (by linarith only [hQ_gt8])
      have hQre_lower : 1 - |s₂| * Real.log ‖Q‖ < Q.re := by
        have hs₂_low : -(|s₂| * Real.log ‖Q‖) ≤ s₂ * Real.log ‖Q‖ := by
          have := mul_le_mul_of_nonneg_right (neg_abs_le s₂) hlogQ_pos.le
          linarith only [this]
        have hq1 : 1 < q.re := lt_of_le_of_lt hθ₁ (lt_trans hθ hq_re)
        rw [Complex.sub_re] at hslope
        linarith only [hslope, hs₂_low, hq1]
      have hQre_abs : |Q.re| ≤ 1 + |s₂| * Real.log ‖Q‖ := by
        have hnn : 0 ≤ |s₂| * Real.log ‖Q‖ := mul_nonneg (abs_nonneg s₂) hlogQ_pos.le
        rw [abs_le]
        exact ⟨by linarith only [hQre_lower], by linarith only [hQre1, hnn]⟩
      have hQre_small : |Q.re| < ‖Q‖ / (4 * (1 + α₁)) := by
        have hlog_sqrt := real_log_le_two_sqrt hQ_pos
        have hsqrt1 : 1 ≤ Real.sqrt ‖Q‖ := by linarith only [hK16, hsqrtQ_gt]
        have hmul_log := mul_le_mul_of_nonneg_left hlog_sqrt (abs_nonneg s₂)
        have h1 : 1 + |s₂| * Real.log ‖Q‖ ≤ (1 + 2 * |s₂|) * Real.sqrt ‖Q‖ := by
          have hmul1 : 1 ≤ 1 * Real.sqrt ‖Q‖ := by linarith only [hsqrt1]
          linarith only [hmul_log, hmul1]
        have h2_K : 4 * (1 + α₁) * (1 + 2 * |s₂|) < K_sec := by
          have hle_s : 4 * (1 + 2 * |s₂|) ≤ 8 * (1 + |s₂|) := by linarith [abs_nonneg s₂]
          have hmul_s := mul_le_mul_of_nonneg_left hle_s h1α₁.le
          have hexp : (1 + α₁) * (8 * (1 + |s₂|)) = 8 * (1 + α₁) * (1 + |s₂|) := by ring
          have hexp2 : (1 + α₁) * (4 * (1 + 2 * |s₂|)) = 4 * (1 + α₁) * (1 + 2 * |s₂|) := by ring
          linarith only [hmul_s, hexp, hexp2, hα₂]
        have h2 : 4 * (1 + α₁) * (1 + 2 * |s₂|) < Real.sqrt ‖Q‖ := lt_trans h2_K hsqrtQ_gt
        have hsqrt_pos : 0 < Real.sqrt ‖Q‖ := Real.sqrt_pos.mpr hQ_pos
        have h3 : |Q.re| < Real.sqrt ‖Q‖ * Real.sqrt ‖Q‖ / (4 * (1 + α₁)) := by
          have hden : 0 < 4 * (1 + α₁) := by positivity
          rw [lt_div_iff₀ hden]
          have hle_a : |Q.re| * (4 * (1 + α₁)) ≤
              ((1 + 2 * |s₂|) * Real.sqrt ‖Q‖) * (4 * (1 + α₁)) :=
            mul_le_mul_of_nonneg_right (le_trans hQre_abs h1) hden.le
          have hlt_b : (4 * (1 + α₁) * (1 + 2 * |s₂|)) * Real.sqrt ‖Q‖ <
              Real.sqrt ‖Q‖ * Real.sqrt ‖Q‖ := mul_lt_mul_of_pos_right h2 hsqrt_pos
          have hring : ((1 + 2 * |s₂|) * Real.sqrt ‖Q‖) * (4 * (1 + α₁)) =
              (4 * (1 + α₁) * (1 + 2 * |s₂|)) * Real.sqrt ‖Q‖ := by ring
          linarith only [hle_a, hlt_b, hring]
        rwa [Real.mul_self_sqrt hQ_pos.le] at h3
      have hQim_large : (3 / 4 : ℝ) * ‖Q‖ < |Q.im| := by
        have hsum := Complex.norm_le_abs_re_add_abs_im Q
        have hQre_q : |Q.re| < ‖Q‖ / 4 := by
          calc |Q.re| < ‖Q‖ / (4 * (1 + α₁)) := hQre_small
            _ ≤ ‖Q‖ / 4 := div_le_div_of_nonneg_left hQ_pos.le (by norm_num) (by linarith only [hα₁])
        linarith only [hsum, hQre_q]
      have hQ_gt_α₂ : 4 * α₂ + 8 < ‖Q‖ := by
        have hlt_K : 4 * α₂ + 8 < K_sec := by
          have h1 : 0 ≤ 8 * (1 + α₁) * (1 + |s₂|) := mul_nonneg (by positivity) (by positivity)
          linarith only [h1]
        have h1_le : 1 ≤ K_sec := by linarith only [hK16]
        have hK_le_sq : K_sec ≤ K_sec ^ 2 := by nlinarith only [h1_le]
        linarith only [hlt_K, hK_le_sq, hQT_K]
      let uQ : ℝ := if upper then Q.im else -Q.im
      have huQ_abs : |uQ| = |Q.im| := by cases upper <;> simp [uQ]
      have huQ_pos : 0 < uQ := by
        by_contra hle
        push Not at hle
        have habs : |Q.im| = -uQ := by rw [← huQ_abs, abs_of_nonpos hle]
        have hu_sec : -(α₂ * Q.re) < uQ := hQ_sec
        have hlt_α₂ : |Q.im| < α₂ := by
          have hmul : α₂ * Q.re < α₂ * 1 := mul_lt_mul_of_pos_left hQre1 hα₂
          linarith only [habs, hu_sec, hmul]
        linarith only [hlt_α₂, hQim_large, hQ_gt_α₂, hα₂]
      have huQ_eq : uQ = |Q.im| := by rw [← huQ_abs, abs_of_pos huQ_pos]
      have hp'2_re_bound : |α₁ * p'.2.re| < ‖Q‖ / 2 := by
        rw [abs_mul, abs_of_pos hα₁]
        have hp'2_re_abs : |p'.2.re| ≤ |Q.re| + δ := by
          have h1 := (abs_le.mp hQre_diff).1
          have h2 := (abs_le.mp hQre_diff).2
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le Q.re], by linarith [le_abs_self Q.re]⟩
        have hprod : α₁ * |Q.re| < ‖Q‖ / 4 := by
          have hlt := mul_lt_mul_of_pos_left hQre_small hα₁
          calc α₁ * |Q.re| < α₁ * (‖Q‖ / (4 * (1 + α₁))) := hlt
            _ ≤ (1 + α₁) * (‖Q‖ / (4 * (1 + α₁))) :=
                mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
            _ = ‖Q‖ / 4 := by field_simp [h1α₁.ne']
        have hα₁δ : α₁ * δ < ‖Q‖ / 4 := by
          have hα₁_K : α₁ < K_sec := by
            have h1 : 8 * (1 + α₁) * 1 ≤ 8 * (1 + α₁) * (1 + |s₂|) :=
              mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s₂]) (by positivity)
            linarith only [h1, hα₁, hα₂]
          have h1_le : 1 ≤ K_sec := by linarith only [hK16]
          have hK_le_sq : K_sec ≤ K_sec ^ 2 := by nlinarith only [h1_le]
          have hle_q := mul_le_mul_of_nonneg_left hδ_q hα₁.le
          linarith only [hle_q, hα₁_K, hK_le_sq, hQT_K]
        have hmul_re := mul_le_mul_of_nonneg_left hp'2_re_abs hα₁.le
        linarith only [hmul_re, hprod, hα₁δ]
      have hneg_bound : -(α₁ * p'.2.re) < ‖Q‖ / 2 :=
        lt_of_le_of_lt (neg_le_abs _) hp'2_re_bound
      cases upper with
      | true =>
        simp only [uQ, ite_true] at huQ_eq ⊢
        have him_low := (abs_le.mp hQim_diff).1
        linarith only [huQ_eq, hQim_large, him_low, hdQ, hδ_q, hneg_bound, hQ_gt8]
      | false =>
        simp only [uQ, Bool.false_eq_true, ite_false] at huQ_eq ⊢
        have him_up := (abs_le.mp hQim_diff).2
        linarith only [huQ_eq, hQim_large, him_up, hdQ, hδ_q, hneg_bound, hQ_gt8]

lemma norm_chargePower (d : ℕ) (j : ℤ) (z : ℂ) :
    ‖chargePower d j z‖ = ‖z‖ ^ ((j : ℝ) / d) := by
  unfold chargePower
  have hcast : ((j : ℂ) / (d : ℂ)) = (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_cpow_real]

lemma rpow_neg_mul_log_lt {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ T_log : ℝ, 1 ≤ T_log ∧ ∀ x : ℝ, T_log < x → x ^ (-(1 : ℝ) / d) * (Real.log x + 4) < ε := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have h2dn_pos : 0 < 2 * d := by omega
  let A : ℝ := (2 * (d : ℝ) + 4) / ε + 1
  have hA_gt1 : 1 < A := by
    have : 0 < (2 * (d : ℝ) + 4) / ε := div_pos (by positivity) hε
    linarith
  have hA_pos : 0 < A := by linarith
  refine ⟨max 1 (A ^ (2 * d)), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxA : A ^ (2 * d) < x := lt_of_le_of_lt (le_max_right _ _) hx
  let u : ℝ := x ^ ((1 : ℝ) / (2 * (d : ℝ)))
  have hu1 : 1 < u := Real.one_lt_rpow hx1 (div_pos one_pos h2d_pos)
  have hu0 : 0 < u := by linarith
  have hu_pow : u ^ (2 * d) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    have hmul : (1 : ℝ) / (2 * (d : ℝ)) * ((2 * d : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hd_pos.ne']
    rw [hmul, Real.rpow_one]
  have hAu : A < u := by
    rw [← hu_pow] at hxA
    by_contra hle
    have hpow_le : u ^ (2 * d) ≤ A ^ (2 * d) := pow_le_pow_left₀ hu0.le (le_of_not_gt hle) _
    linarith
  have hlog_u : Real.log u = (1 / (2 * (d : ℝ))) * Real.log x := Real.log_rpow hx0 _
  have hlog_x : Real.log x = 2 * (d : ℝ) * Real.log u := by
    have := congrArg (fun t => 2 * (d : ℝ) * t) hlog_u
    have hcancel : 2 * (d : ℝ) * (1 / (2 * (d : ℝ)) * Real.log x) = Real.log x := by
      field_simp [hd_pos.ne']
    linarith
  have hlog_le : Real.log x + 4 ≤ (2 * (d : ℝ) + 4) * u := by
    have hlu : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
    have hmul := mul_le_mul_of_nonneg_left hlu h2d_pos.le
    nlinarith [hu1]
  have hrpow_u : x ^ (-(1 : ℝ) / d) = (u * u)⁻¹ := by
    have huu : u * u = x ^ ((1 : ℝ) / d) := by
      dsimp [u]
      rw [← Real.rpow_add hx0]
      congr 1; ring
    rw [huu, neg_div, Real.rpow_neg hx0.le]
  calc x ^ (-(1 : ℝ) / d) * (Real.log x + 4)
      = (u * u)⁻¹ * (Real.log x + 4) := by rw [hrpow_u]
    _ ≤ (u * u)⁻¹ * ((2 * (d : ℝ) + 4) * u) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (2 * (d : ℝ) + 4) / u := by field_simp [hu0.ne']
    _ < (2 * (d : ℝ) + 4) / A :=
        div_lt_div_of_pos_left (by positivity) hA_pos hAu
    _ < ε := by
        rw [div_lt_iff₀ hA_pos]
        have hmulA : A * ε = 2 * (d : ℝ) + 4 + ε := by
          dsimp [A]; field_simp [hε.ne']
        linarith

lemma wide_argMem_of_clockRoom_argMem {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hθ₀ : 1 < θ₀) (hα₀ : 0 < α₀)
    (harg : ∀ (upper : Bool) (q Q : ℂ), (q, Q) ∈ additiveAClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (r / 2)) :
    ∃ T_arg : ℝ, 0 ≤ T_arg ∧ ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 (39 * r / 40) := by
  obtain ⟨T_log, hT_log1, hT_log⟩ := rpow_neg_mul_log_lt hd (half_pos hr)
  let K_wide : ℝ := 120 * (2 * |s₀| + 4)
  let T_arg : ℝ := max T_log (max 100 (K_wide ^ 2))
  have hT_arg0 : 0 ≤ T_arg := le_trans (by linarith) (le_max_left _ _)
  refine ⟨T_arg, hT_arg0, fun upper q Q hqQ hQT => ?_⟩
  rcases hqQ with ⟨hq_re, hratio, hslope, hq_sec, hQ_sec⟩
  dsimp only at hq_re hratio hslope hq_sec hQ_sec
  have hQ_log : T_log < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQT
  have hQ_100 : 100 < ‖Q‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQT
  have hQ_K : K_wide ^ 2 < ‖Q‖ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQT
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
  have hq_re1 : 1 < q.re := lt_trans hθ₀ hq_re
  have hq_norm1 : 1 < ‖q‖ := lt_of_lt_of_le hq_re1 (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith
  have hK_pos : 0 < K_wide := by dsimp [K_wide]; positivity
  have hsqrtQ_gt : K_wide < Real.sqrt ‖Q‖ := by
    by_contra hle
    have hnn : 0 ≤ Real.sqrt ‖Q‖ := Real.sqrt_nonneg ‖Q‖
    have hsq : Real.sqrt ‖Q‖ ^ 2 ≤ K_wide ^ 2 :=
      sq_le_sq' (by linarith only [hnn, hK_pos]) (le_of_not_gt hle)
    rw [Real.sq_sqrt hQ_pos.le] at hsq
    linarith only [hsq, hQ_K]
  have hlogQ_pos : 0 < Real.log ‖Q‖ := Real.log_pos (by linarith only [hQ_100])
  let M : ℝ := (2 * |s₀| + 1) * Real.log ‖Q‖ + 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM1_pos : 0 < M + 1 := by linarith only [hM_pos]
  have hM1_lt : M + 1 < ‖Q‖ / 60 := by
    have hlog_sqrt := real_log_le_two_sqrt hQ_pos
    have hsqrt1 : 1 ≤ Real.sqrt ‖Q‖ := by
      have : 1 ≤ K_wide := by dsimp [K_wide]; linarith [abs_nonneg s₀]
      linarith only [this, hsqrtQ_gt]
    have hmul_log := mul_le_mul_of_nonneg_left hlog_sqrt (by positivity : 0 ≤ 2 * |s₀| + 1)
    have h1 : M + 1 ≤ 2 * (2 * |s₀| + 4) * Real.sqrt ‖Q‖ := by
      dsimp [M]
      nlinarith [abs_nonneg s₀, hsqrt1, hmul_log]
    have h2 : 60 * (2 * (2 * |s₀| + 4)) * Real.sqrt ‖Q‖ < Real.sqrt ‖Q‖ * Real.sqrt ‖Q‖ := by
      have hK_eq : 60 * (2 * (2 * |s₀| + 4)) = K_wide := by dsimp [K_wide]; ring
      rw [hK_eq]
      exact mul_lt_mul_of_pos_right hsqrtQ_gt (Real.sqrt_pos.mpr hQ_pos)
    rw [Real.mul_self_sqrt hQ_pos.le] at h2
    linarith only [h1, h2]
  let Z : ℂ := (41 / 30 : ℂ) * Q
  let Q' : ℂ := Z + (M : ℂ)
  have hZ_norm : ‖Z‖ = (41 / 30 : ℝ) * ‖Q‖ := by
    simp only [Z, norm_mul]
    norm_num
  have hQ'_sub_Z : ‖Q' - Z‖ = M := by
    have : Q' - Z = (M : ℂ) := by dsimp [Q']; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
  have hQ'_norm_low : (81 / 60 : ℝ) * ‖Q‖ < ‖Q'‖ := by
    have htri := norm_sub_norm_le Z (Z - Q')
    have hrev : Z - (Z - Q') = Q' := by ring
    have hn : ‖Z - Q'‖ = M := by rw [norm_sub_rev, hQ'_sub_Z]
    have := norm_sub_norm_le Z (-((M : ℂ)))
    have hadd : ‖Z‖ - ‖Q' - Z‖ ≤ ‖Q'‖ := by
      have h := norm_le_norm_add_norm_sub' Z Q'
      rw [norm_sub_rev] at h
      linarith
    linarith only [hadd, hZ_norm, hQ'_sub_Z, hM1_lt]
  have hQ'_norm_up : ‖Q'‖ < (83 / 60 : ℝ) * ‖Q‖ := by
    have htri : ‖Q'‖ ≤ ‖Z‖ + ‖(M : ℂ)‖ := norm_add_le Z (M : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos] at htri
    linarith only [htri, hZ_norm, hM1_lt]
  have hQ'_pos : 0 < ‖Q'‖ := by linarith only [hQ_pos, hQ'_norm_low]
  have hQre_low : 1 - |s₀| * Real.log ‖Q‖ < Q.re := by
    have hs₀_low : -(|s₀| * Real.log ‖Q‖) ≤ s₀ * Real.log ‖Q‖ := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le s₀) hlogQ_pos.le
      linarith only [this]
    rw [Complex.sub_re] at hslope
    linarith only [hslope, hs₀_low, hq_re1]
  have hqQ'_mem : (q, Q') ∈ additiveAClockRoom θ₀ s₀ α₀ upper := by
    refine ⟨hq_re, ?_, ?_, hq_sec, ?_⟩
    · linarith only [hratio, hQ'_norm_low, hQ_pos]
    · have hlog_diff_up : Real.log ‖Q'‖ - Real.log ‖Q‖ ≤ 1 := by
        rw [← Real.log_div hQ'_pos.ne' hQ_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hQ'_pos hQ_pos)
        have hdiv : ‖Q'‖ / ‖Q‖ ≤ 2 := by
          rw [div_le_iff₀ hQ_pos]; linarith only [hQ'_norm_up, hQ_pos]
        linarith only [hle, hdiv]
      have hlog_diff_low : 0 ≤ Real.log ‖Q'‖ - Real.log ‖Q‖ := by
        have hge : ‖Q‖ ≤ ‖Q'‖ := by linarith only [hQ'_norm_low, hQ_pos]
        linarith [Real.log_le_log hQ_pos hge]
      have hs₀_log : s₀ * Real.log ‖Q'‖ ≤ s₀ * Real.log ‖Q‖ + |s₀| := by
        have habs : |Real.log ‖Q'‖ - Real.log ‖Q‖| ≤ 1 :=
          abs_le.mpr ⟨by linarith only [hlog_diff_low], hlog_diff_up⟩
        have hmul : |s₀ * (Real.log ‖Q'‖ - Real.log ‖Q‖)| ≤ |s₀| * 1 := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg s₀)
        have hup := (abs_le.mp hmul).2
        linarith only [hup]
      have hQ're : Q'.re = (41 / 30 : ℝ) * Q.re + M := by
        simp [Q', Z, Complex.add_re, Complex.mul_re]
      dsimp only
      rw [Complex.sub_re] at hslope ⊢
      rw [hQ're]
      have h11 : (11 / 30 : ℝ) * (1 - |s₀| * Real.log ‖Q‖) < (11 / 30 : ℝ) * Q.re :=
        mul_lt_mul_of_pos_left hQre_low (by norm_num)
      have hM_exp : M = 2 * (|s₀| * Real.log ‖Q‖) + Real.log ‖Q‖ + 2 := by
        dsimp [M]; ring
      have h_abs_log : |s₀| ≤ |s₀| * Real.log ‖Q‖ := by
        have hlog1 : 1 ≤ Real.log ‖Q‖ := by
          have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
            linarith [Real.add_one_le_exp (-1 / 2)]
          have hexp_pos : Real.exp (1 / 2) ≤ 2 := by
            have hinv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
            rw [hinv] at hexp_half
            have hepos : 0 < Real.exp (1 / 2) := Real.exp_pos _
            have hmul := mul_le_mul_of_nonneg_right hexp_half hepos.le
            rw [inv_mul_cancel₀ hepos.ne'] at hmul
            linarith
          have hexp1_le4 : Real.exp 1 ≤ 4 := by
            have hadd : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
              rw [← Real.exp_add]; norm_num
            rw [hadd]
            nlinarith [Real.exp_pos (1 / 2)]
          have hexp : Real.exp 1 < ‖Q‖ := by linarith only [hexp1_le4, hQ_100]
          have := Real.log_lt_log (Real.exp_pos 1) hexp
          rw [Real.log_exp] at this
          exact this.le
        exact le_mul_of_one_le_right (abs_nonneg s₀) hlog1
      linarith only [hs₀_log, hslope, h11, hM_exp, h_abs_log, hlogQ_pos, abs_nonneg s₀]
    · have hQ're : Q'.re = (41 / 30 : ℝ) * Q.re + M := by
        simp [Q', Z, Complex.add_re, Complex.mul_re]
      have hQ'im : Q'.im = (41 / 30 : ℝ) * Q.im := by
        simp [Q', Z, Complex.add_im, Complex.mul_im]
      have hαM : 0 < α₀ * M := mul_pos hα₀ hM_pos
      cases upper with
      | true =>
        simp only [ite_true] at hQ_sec ⊢
        rw [hQ're, hQ'im]
        have hmul := mul_lt_mul_of_pos_left hQ_sec (by norm_num : (0 : ℝ) < 41 / 30)
        linarith only [hmul, hαM]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hQ_sec ⊢
        rw [hQ're, hQ'im]
        have hmul := mul_lt_mul_of_pos_left hQ_sec (by norm_num : (0 : ℝ) < 41 / 30)
        linarith only [hmul, hαM]
  have hζ'_ball : chargeArguments d q Q' ∈ Metric.ball 0 (r / 2) := harg upper q Q' hqQ'_mem
  have hζ'_i : ∀ i : Fin 5, ‖chargeArguments d q Q' i‖ < r / 2 := by
    intro i
    have hnorm : ‖chargeArguments d q Q'‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hζ'_ball
    exact lt_of_le_of_lt (norm_le_pi_norm (chargeArguments d q Q') i) hnorm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_le1 : (1 : ℝ) / d ≤ 1 := div_le_one_of_le₀ hd_ge1 hd_pos.le
  have hexp_nn : 0 ≤ (1 : ℝ) / d := by positivity
  have hratio_rpow : (‖Q'‖ / ‖Q‖) ^ ((1 : ℝ) / d) ≤ 83 / 60 := by
    have hdiv_le : ‖Q'‖ / ‖Q‖ ≤ 83 / 60 := by
      rw [div_le_iff₀ hQ_pos]; linarith only [hQ'_norm_up]
    calc (‖Q'‖ / ‖Q‖) ^ ((1 : ℝ) / d)
        ≤ (83 / 60 : ℝ) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow (by positivity) hdiv_le hexp_nn
      _ ≤ (83 / 60 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
      _ = 83 / 60 := Real.rpow_one _
  have hζ0_eq : ‖chargeArguments d q Q 0‖ =
      ‖chargeArguments d q Q' 0‖ * (‖Q'‖ / ‖Q‖) ^ ((1 : ℝ) / d) := by
    simp only [chargeArguments, Matrix.cons_val_zero, norm_mul, norm_chargePower, Int.cast_one,
      Int.cast_neg]
    rw [Real.div_rpow hQ'_pos.le hQ_pos.le, neg_div, Real.rpow_neg hQ_pos.le,
      Real.rpow_neg hQ'_pos.le]
    have hQ'_rpow_pos : 0 < ‖Q'‖ ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hQ'_pos _
    field_simp [hQ'_rpow_pos.ne']
  have hζ0_lt : ‖chargeArguments d q Q 0‖ < (83 / 120 : ℝ) * r := by
    rw [hζ0_eq]
    calc ‖chargeArguments d q Q' 0‖ * (‖Q'‖ / ‖Q‖) ^ ((1 : ℝ) / d)
        ≤ ‖chargeArguments d q Q' 0‖ * (83 / 60) :=
          mul_le_mul_of_nonneg_left hratio_rpow (norm_nonneg _)
      _ < (r / 2) * (83 / 60) := mul_lt_mul_of_pos_right (hζ'_i 0) (by norm_num)
      _ = (83 / 120 : ℝ) * r := by ring
  have hball_slit : ∀ z ∈ Metric.ball Z (M + 1), z ∈ Complex.slitPlane := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Complex.mem_slitPlane_iff]
    by_cases hZre : M + 1 < Z.re
    · left
      have hre_diff : |z.re - Z.re| ≤ ‖z - Z‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have := (abs_le.mp hre_diff).1
      linarith only [this, hz, hZre]
    · right
      push Not at hZre
      have hZre_low : -2 * (M + 1) < Z.re := by
        have hZre_eq : Z.re = (41 / 30 : ℝ) * Q.re := by simp [Z, Complex.mul_re]
        have hM_exp : M = 2 * (|s₀| * Real.log ‖Q‖) + Real.log ‖Q‖ + 2 := by
          dsimp [M]; ring
        rw [hZre_eq]
        have hmul := mul_lt_mul_of_pos_left hQre_low (by norm_num : (0 : ℝ) < 41 / 30)
        have habs_log_nn : 0 ≤ |s₀| * Real.log ‖Q‖ := mul_nonneg (abs_nonneg s₀) hlogQ_pos.le
        linarith only [hmul, hM_exp, hlogQ_pos, habs_log_nn]
      have hZre_abs : |Z.re| ≤ 2 * (M + 1) :=
        abs_le.mpr ⟨by linarith only [hZre_low], by linarith only [hZre, hM1_pos]⟩
      have hZim_abs : M + 1 < |Z.im| := by
        have hsum := Complex.norm_le_abs_re_add_abs_im Z
        linarith only [hsum, hZ_norm, hZre_abs, hM1_lt, hQ_pos]
      have him_diff : |z.im - Z.im| ≤ ‖z - Z‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      intro hzim0
      rw [hzim0, zero_sub, abs_neg] at him_diff
      linarith only [him_diff, hz, hZim_abs]
  have hlog_Q'_Z : ‖Complex.log Q' - Complex.log Z‖ ≤ 1 / 60 := by
    have hdiff_log : ∀ z ∈ Metric.ball Z (M + 1), DifferentiableAt ℂ Complex.log z :=
      fun z hz => Complex.differentiableAt_log (hball_slit z hz)
    have hbound_log : ∀ z ∈ Metric.ball Z (M + 1), ‖deriv Complex.log z‖ ≤ ‖Q‖⁻¹ := by
      intro z hz
      have hz_slit := hball_slit z hz
      rw [(Complex.hasDerivAt_log hz_slit).deriv, norm_inv]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_norm : ‖Q‖ < ‖z‖ := by
        have h := norm_le_norm_add_norm_sub' Z z
        rw [norm_sub_rev] at h
        linarith only [h, hZ_norm, hz, hM1_lt, hQ_pos]
      exact inv_anti₀ hQ_pos hz_norm.le
    have hZ_in : Z ∈ Metric.ball Z (M + 1) := Metric.mem_ball_self hM1_pos
    have hQ'_in : Q' ∈ Metric.ball Z (M + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hQ'_sub_Z]; linarith only
    have hmvt := (convex_ball Z (M + 1)).norm_image_sub_le_of_norm_deriv_le
      hdiff_log hbound_log hZ_in hQ'_in
    rw [hQ'_sub_Z] at hmvt
    calc ‖Complex.log Q' - Complex.log Z‖ ≤ ‖Q‖⁻¹ * M := hmvt
      _ = M / ‖Q‖ := by ring
      _ ≤ 1 / 60 := by rw [div_le_iff₀ hQ_pos]; linarith only [hM1_lt]
  have hlog_Z_Q : Complex.log Z = Complex.log Q + (Real.log (41 / 30) : ℂ) := by
    have hZ_mul : Z = Q * ((41 / 30 : ℝ) : ℂ) := by dsimp [Z]; norm_num; ring
    have hc_ne : ((41 / 30 : ℝ) : ℂ) ≠ 0 := by norm_num
    have harg_c : ((41 / 30 : ℝ) : ℂ).arg = 0 :=
      Complex.arg_ofReal_of_nonneg (by norm_num)
    have hIoc : Q.arg + ((41 / 30 : ℝ) : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_c, add_zero]
      exact ⟨Complex.neg_pi_lt_arg Q, Complex.arg_le_pi Q⟩
    rw [hZ_mul, Complex.log_mul hQ_ne hc_ne hIoc, Complex.ofReal_log (by norm_num)]
  have hlog_Q'_Q : ‖Complex.log Q' - Complex.log Q‖ ≤ 23 / 60 := by
    have hsub : Complex.log Q' - Complex.log Q =
        (Complex.log Q' - Complex.log Z) + (Real.log (41 / 30) : ℂ) := by
      rw [hlog_Z_Q]; ring
    have h41_pos : (0 : ℝ) < 41 / 30 := by norm_num
    have h41_nn : 0 ≤ Real.log (41 / 30) := Real.log_nonneg (by norm_num)
    have h41_le : Real.log (41 / 30) ≤ 11 / 30 := by
      linarith [Real.log_le_sub_one_of_pos h41_pos]
    calc ‖Complex.log Q' - Complex.log Q‖
        ≤ ‖Complex.log Q' - Complex.log Z‖ + ‖(Real.log (41 / 30) : ℂ)‖ := by
          rw [hsub]; exact norm_add_le _ _
      _ ≤ 1 / 60 + 11 / 30 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h41_nn]
          linarith only [hlog_Q'_Z, h41_le]
      _ = 23 / 60 := by norm_num
  have hζ1_lt : ‖chargeArguments d q Q 1‖ < (39 / 40 : ℝ) * r := by
    have h1 : ‖chargeArguments d q Q 1‖ =
        ‖chargeArguments d q Q 0‖ * ‖Complex.log Q - Complex.log q‖ := by
      simp only [chargeArguments, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul]
    have h1' : ‖chargeArguments d q Q' 1‖ =
        ‖chargeArguments d q Q' 0‖ * ‖Complex.log Q' - Complex.log q‖ := by
      simp only [chargeArguments, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul]
    have hlog_tri : ‖Complex.log Q - Complex.log q‖ ≤
        ‖Complex.log Q' - Complex.log q‖ + ‖Complex.log Q' - Complex.log Q‖ := by
      have : Complex.log Q - Complex.log q =
          (Complex.log Q' - Complex.log q) - (Complex.log Q' - Complex.log Q) := by ring
      rw [this]; exact norm_sub_le _ _
    rw [h1]
    calc ‖chargeArguments d q Q 0‖ * ‖Complex.log Q - Complex.log q‖
        ≤ ‖chargeArguments d q Q 0‖ *
            (‖Complex.log Q' - Complex.log q‖ + ‖Complex.log Q' - Complex.log Q‖) :=
          mul_le_mul_of_nonneg_left hlog_tri (norm_nonneg _)
      _ = ‖chargeArguments d q Q' 1‖ * (‖Q'‖ / ‖Q‖) ^ ((1 : ℝ) / d) +
            ‖chargeArguments d q Q 0‖ * ‖Complex.log Q' - Complex.log Q‖ := by
          rw [hζ0_eq, h1']; ring
      _ ≤ (r / 2) * (83 / 60) + ((83 / 120 : ℝ) * r) * (23 / 60) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (hζ'_i 1).le hratio_rpow (by positivity) (by positivity)
          · exact mul_le_mul hζ0_lt.le hlog_Q'_Q (norm_nonneg _) (by positivity)
      _ < (39 / 40 : ℝ) * r := by linarith only [hr]
  have hlogQ_norm : ‖Complex.log Q‖ ≤ Real.log ‖Q‖ + 4 := by
    have hle := Complex.norm_le_abs_re_add_abs_im (Complex.log Q)
    rw [Complex.log_re, Complex.log_im, abs_of_pos hlogQ_pos] at hle
    have harg_pi := Complex.abs_arg_le_pi Q
    have hpi4 := Real.pi_lt_four
    linarith only [hle, harg_pi, hpi4]
  have hlogq_norm : ‖Complex.log q‖ ≤ Real.log ‖Q‖ + 4 := by
    have hle := Complex.norm_le_abs_re_add_abs_im (Complex.log q)
    have hlogq_pos : 0 < Real.log ‖q‖ := Real.log_pos hq_norm1
    have hlogq_Q : Real.log ‖q‖ ≤ Real.log ‖Q‖ :=
      Real.log_le_log hq_pos (by linarith only [hratio, hq_pos])
    rw [Complex.log_re, Complex.log_im, abs_of_pos hlogq_pos] at hle
    have harg_pi := Complex.abs_arg_le_pi q
    have hpi4 := Real.pi_lt_four
    linarith only [hle, hlogq_Q, harg_pi, hpi4]
  have hζ2_lt : ‖chargeArguments d q Q 2‖ < r / 2 := by
    have h2 : ‖chargeArguments d q Q 2‖ = ‖Q‖ ^ (-(1 : ℝ) / d) * ‖Complex.log Q‖ := by
      simp only [chargeArguments, Matrix.cons_val, norm_mul, norm_chargePower, Int.cast_neg,
        Int.cast_one]
    rw [h2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlogQ_norm (by positivity)) (hT_log ‖Q‖ hQ_log)
  have hζ3_lt : ‖chargeArguments d q Q 3‖ < r / 2 := by
    have h3 : ‖chargeArguments d q Q 3‖ = ‖Q‖ ^ (-(1 : ℝ) / d) * ‖Complex.log q‖ := by
      simp only [chargeArguments, Matrix.cons_val, norm_mul, norm_chargePower, Int.cast_neg,
        Int.cast_one]
    rw [h3]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlogq_norm (by positivity)) (hT_log ‖Q‖ hQ_log)
  have hζ4_lt : ‖chargeArguments d q Q 4‖ < r / 2 := by
    have h4 : chargeArguments d q Q 4 = chargeArguments d q Q' 4 := rfl
    rw [h4]; exact hζ'_i 4
  rw [Metric.mem_ball, dist_zero_right]
  refine (pi_norm_lt_iff (by positivity : 0 < 39 * r / 40)).mpr fun i => ?_
  fin_cases i
  · change ‖chargeArguments d q Q 0‖ < 39 * r / 40; linarith only [hζ0_lt, hr]
  · change ‖chargeArguments d q Q 1‖ < 39 * r / 40; linarith only [hζ1_lt, hr]
  · change ‖chargeArguments d q Q 2‖ < 39 * r / 40; linarith only [hζ2_lt, hr]
  · change ‖chargeArguments d q Q 3‖ < 39 * r / 40; linarith only [hζ3_lt, hr]
  · change ‖chargeArguments d q Q 4‖ < 39 * r / 40; linarith only [hζ4_lt, hr]

lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (f' : ι → ℂ)
    (x : ℂ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℂ)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    have hfun : (fun y => f a y + ∑ i ∈ s, f i y) = (fun y => ∑ i ∈ insert a s, f i y) := by
      funext y; simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha]
    exact hfun ▸ hadd

lemma hasFDerivAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (f' : ι → E →L[ℂ] ℂ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℂ) x
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    have hfun : (fun y => f a y + ∑ i ∈ s, f i y) = (fun y => ∑ i ∈ insert a s, f i y) := by
      funext y; simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha]
    exact hfun ▸ hadd

lemma norm_deriv_le_of_doubled_ball {g : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball c (2 * r)))
    (hB : ∀ u ∈ Metric.ball c (2 * r), ‖g u‖ ≤ B)
    {u : ℂ} (hu : u ∈ Metric.ball c r) : ‖deriv g u‖ ≤ B / r := by
  have hsub : Metric.closedBall u r ⊆ Metric.ball c (2 * r) := by
    intro z hz
    refine Metric.mem_ball.2 (lt_of_le_of_lt (dist_triangle z u c) ?_)
    rw [two_mul]
    exact add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hz) (Metric.mem_ball.1 hu)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.diffContOnCl_ball hsub) fun z hz => hB z (hsub (Metric.sphere_subset_closedBall hz))

lemma deriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → ℂ} {p v : E} (hG : DifferentiableAt ℂ G p) :
    deriv (fun t : ℂ => G (p + t • v)) 0 = fderiv ℂ G p v := by
  have hγ : HasDerivAt (fun t : ℂ => p + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id 0
    have h2 : HasDerivAt (fun t : ℂ => t • v) v 0 := by simpa using h1.smul_const v
    exact h2.const_add p
  have hp : p = (fun t : ℂ => p + t • v) 0 := by simp
  have hcomp : HasDerivAt (G ∘ (fun t : ℂ => p + t • v)) (fderiv ℂ G p v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hG.hasFDerivAt hγ hp
  exact hcomp.deriv

lemma norm_fderiv_apply_le_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → ℂ} {p v : E} {η B : ℝ} (hη : 0 < η)
    (hdiff : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), DifferentiableAt ℂ G (p + t • v))
    (hB : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖G (p + t • v)‖ ≤ B) :
    ‖fderiv ℂ G p v‖ ≤ B / η := by
  let g : ℂ → ℂ := fun t => G (p + t • v)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := by
    intro t ht
    have haff : Differentiable ℂ (fun u : ℂ => p + u • v) :=
      (differentiable_id.smul_const v).const_add p
    exact ((hdiff t ht).comp t (haff t)).differentiableWithinAt
  have hp_diff : DifferentiableAt ℂ G p := by
    simpa using hdiff 0 (Metric.mem_ball_self (by positivity))
  have hbound := norm_deriv_le_of_doubled_ball hη hg_diff hB (Metric.mem_ball_self hη)
  rwa [deriv_comp_add_smul hp_diff] at hbound

lemma nat_succ_mul_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * t ^ n ≤ 1 / (1 - t) := by
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, t ^ k) * (1 - t) = 1 - t ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hle_sum : ((n + 1 : ℕ) : ℝ) * t ^ n ≤ ∑ k ∈ Finset.range (n + 1), t ^ k := by
    have hconst : ∑ _k ∈ Finset.range (n + 1), t ^ n = ((n + 1 : ℕ) : ℝ) * t ^ n := by
      simp [Finset.sum_const]
    rw [← hconst]
    refine Finset.sum_le_sum fun k hk => ?_
    exact pow_le_pow_of_le_one ht0 ht1.le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [le_div_iff₀ (sub_pos.mpr ht1)]
  calc ((n + 1 : ℕ) : ℝ) * t ^ n * (1 - t)
      ≤ (∑ k ∈ Finset.range (n + 1), t ^ k) * (1 - t) :=
        mul_le_mul_of_nonneg_right hle_sum (sub_nonneg.mpr ht1.le)
    _ = 1 - t ^ (n + 1) := hgeom (n + 1)
    _ ≤ 1 := by linarith [pow_nonneg ht0 (n + 1)]

def degreeBall (r N : ℕ) : Finset (Fin r → ℕ) :=
  (Finset.univ : Finset (Fin r → Fin (N + 1))).image (fun ν i => (ν i).val)

lemma mem_degreeBall {r N : ℕ} {ν : Fin r → ℕ} :
    ν ∈ degreeBall r N ↔ ∀ i, ν i ≤ N := by
  constructor
  · intro h i
    obtain ⟨μ, _, hμ⟩ := Finset.mem_image.mp h
    have hi : (μ i).val = ν i := congrFun hμ i
    have hle : (μ i).val ≤ N := Nat.lt_succ_iff.mp (μ i).isLt
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
    funext i; rfl

lemma degreeBall_cofinal {r : ℕ} (s : Finset (Fin r → ℕ)) :
    ∃ N, ∀ N', N ≤ N' → s ⊆ degreeBall r N' := by
  refine ⟨s.sum (fun ν => ∑ i, ν i), fun N' hN ν hν => ?_⟩
  rw [mem_degreeBall]
  intro i
  have h1 : ∑ j, ν j ≤ s.sum (fun ν => ∑ i, ν i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hν
  have h2 : ν i ≤ ∑ j, ν j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma summable_geometric_multiIndex (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun κ : Fin r → ℕ => t ^ (∑ i, κ i)) ∧
      (∑' κ : Fin r → ℕ, t ^ (∑ i, κ i)) ≤ ((1 - t)⁻¹) ^ r := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hgeom_1d : ∀ N : ℕ, ∑ k : Fin (N + 1), t ^ k.val ≤ (1 - t)⁻¹ := by
    intro N
    have hsum_eq : (∑ k : Fin (N + 1), t ^ k.val) = ∑ k ∈ Finset.range (N + 1), t ^ k :=
      Fin.sum_univ_eq_sum_range (fun k => t ^ k) (N + 1)
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, t ^ k) * (1 - t) = 1 - t ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    rw [hsum_eq, ← one_div, le_div_iff₀ h1t, hgeom (N + 1)]
    linarith [pow_nonneg ht0 (N + 1)]
  have hsum_ball : ∀ N : ℕ, ∑ κ ∈ degreeBall r N, t ^ (∑ i, κ i) ≤ ((1 - t)⁻¹) ^ r := by
    intro N
    let φ : (Fin r → Fin (N + 1)) → (Fin r → ℕ) := fun μ i => (μ i).val
    have hφ_inj : Function.Injective φ := by
      intro μ₁ μ₂ h
      funext i
      exact Fin.ext (congrFun h i)
    calc ∑ κ ∈ degreeBall r N, t ^ (∑ i, κ i)
        = ∑ μ ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))), t ^ (∑ i, (μ i).val) :=
          Finset.sum_image (fun _ _ _ _ h => hφ_inj h)
      _ = ∑ μ : Fin r → Fin (N + 1), ∏ i : Fin r, t ^ (μ i).val := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ _i : Fin r, ∑ k : Fin (N + 1), t ^ k.val :=
          (Fintype.prod_sum (fun (_ : Fin r) (k : Fin (N + 1)) => t ^ k.val)).symm
      _ ≤ ∏ _i : Fin r, (1 - t)⁻¹ := by
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg ht0 _) ?_
          intro _ _; exact hgeom_1d N
      _ = ((1 - t)⁻¹) ^ r := by simp
  have hsum_finset : ∀ s : Finset (Fin r → ℕ), ∑ κ ∈ s, t ^ (∑ i, κ i) ≤ ((1 - t)⁻¹) ^ r := by
    intro s
    obtain ⟨N, hN⟩ := degreeBall_cofinal s
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hN N le_rfl)
      (fun _ _ _ => pow_nonneg ht0 _)) (hsum_ball N)
  have hnn : ∀ κ : Fin r → ℕ, 0 ≤ t ^ (∑ i, κ i) := fun _ => pow_nonneg ht0 _
  exact ⟨summable_of_sum_le hnn hsum_finset, Real.tsum_le_of_sum_le hnn hsum_finset⟩

lemma norm_chargeMonomial_le {r : ℕ} (ζ : Fin r → ℂ) (κ : Fin r → ℕ) {ρ : ℝ}
    (hζ : ∀ i, ‖ζ i‖ ≤ ρ) :
    ‖chargeMonomial ζ κ‖ ≤ ρ ^ (∑ i, κ i) := by
  unfold chargeMonomial
  calc ‖∏ i, ζ i ^ κ i‖
      ≤ ∏ i, ‖ζ i ^ κ i‖ := Finset.norm_prod_le _ _
    _ = ∏ i, ‖ζ i‖ ^ κ i := by simp
    _ ≤ ∏ i, ρ ^ κ i := by
        refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) ?_
        intro i _; exact pow_le_pow_left₀ (norm_nonneg _) (hζ i) _
    _ = ρ ^ (∑ i, κ i) := Finset.prod_pow_eq_pow_sum _ _ _

lemma analytic_and_deriv_tsum_ball {r : ℕ} {η : ℝ} (hη : 0 < η)
    {f : (Fin r → ℕ) → ℂ → ℂ} {M : (Fin r → ℕ) → ℝ} (hM_sum : Summable M)
    (hf : ∀ κ, AnalyticOnNhd ℂ (f κ) (Metric.ball 0 (4 * η)))
    (hM : ∀ κ, ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), ‖f κ t‖ ≤ M κ) :
    AnalyticOnNhd ℂ (fun t => ∑' κ, f κ t) (Metric.ball 0 (4 * η)) ∧
      Summable (fun κ => deriv (f κ) 0) ∧
      deriv (fun t => ∑' κ, f κ t) 0 = ∑' κ, deriv (f κ) 0 := by
  have h4η : 0 < 4 * η := by positivity
  have h2η : 0 < 2 * η := by positivity
  let g : ℂ → ℂ := fun t => ∑' κ, f κ t
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let V : Set (Fin 1 → ℂ) := e ⁻¹' Metric.ball (0 : ℂ) (4 * η)
  have hV : IsOpen V := Metric.isOpen_ball.preimage e.continuous
  have hnet : TendstoUniformlyOn
      (fun s : Finset (Fin r → ℕ) => fun t => ∑ κ ∈ s, f κ t) g
      Filter.atTop (Metric.ball 0 (4 * η)) :=
    tendstoUniformlyOn_tsum hM_sum (fun κ t ht => hM κ t ht)
  have hseqV : TendstoUniformlyOn
      (fun N : ℕ => fun z : Fin 1 → ℂ => ∑ κ ∈ degreeBall r N, f κ (e z))
      (fun z : Fin 1 → ℂ => g (e z)) Filter.atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hnetε := (Metric.tendstoUniformlyOn_iff.mp hnet) ε hε
    rw [Filter.eventually_atTop] at hnetε ⊢
    obtain ⟨s₀, hs₀⟩ := hnetε
    obtain ⟨N₀, hN₀⟩ := degreeBall_cofinal s₀
    exact ⟨N₀, fun N hN z hz => hs₀ _ (hN₀ N hN) (e z) hz⟩
  have hPana : ∀ N : ℕ, AnalyticOnNhd ℂ
      (fun z : Fin 1 → ℂ => ∑ κ ∈ degreeBall r N, f κ (e z)) V := by
    intro N z hz
    refine Finset.analyticAt_fun_sum _ fun κ _ => ?_
    exact (hf κ (e z) hz).comp (e.analyticAt z)
  have hgV_an : AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => g (e z)) V :=
    Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hV hPana hseqV
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 (4 * η)) := by
    have hcomp := hgV_an.compContinuousLinearMap (u := e.symm.toContinuousLinearMap)
    have hset : e.symm.toContinuousLinearMap ⁻¹' V = Metric.ball 0 (4 * η) := by
      ext t; simp [V]
    have hfun : (fun t : ℂ => g (e (e.symm t))) = g := by
      funext t; simp
    rw [hset] at hcomp
    exact hfun ▸ hcomp
  have hd_bound : ∀ κ, ‖deriv (f κ) 0‖ ≤ M κ / (2 * η) := by
    intro κ
    have hball_eq : Metric.ball (0 : ℂ) (2 * (2 * η)) = Metric.ball 0 (4 * η) := by
      congr 1; ring
    have hf_diff : DifferentiableOn ℂ (f κ) (Metric.ball 0 (2 * (2 * η))) := by
      rw [hball_eq]; exact (hf κ).differentiableOn
    exact norm_deriv_le_of_doubled_ball h2η hf_diff
      (fun t ht => hM κ t (hball_eq ▸ ht)) (Metric.mem_ball_self h2η)
  have hd_sum : Summable (fun κ => deriv (f κ) 0) :=
    Summable.of_norm_bounded (hM_sum.div_const (2 * η)) hd_bound
  have htendsto : Filter.Tendsto (fun s : Finset (Fin r → ℕ) => ∑ κ ∈ s, deriv (f κ) 0)
      Filter.atTop (nhds (deriv g 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM_tend := (Metric.tendsto_nhds.mp hM_sum.hasSum) (ε * η) (mul_pos hε hη)
    filter_upwards [hM_tend] with s hs
    let R_s : ℂ → ℂ := fun t => g t - ∑ κ ∈ s, f κ t
    have hsub_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    have hRs_diff : DifferentiableOn ℂ R_s (Metric.ball 0 (2 * η)) := by
      intro t ht
      have ht4 := hsub_4 ht
      have hg_d := (hg_an t ht4).differentiableAt.hasDerivAt
      have hs_d := hasDerivAt_finset_sum s f (fun κ => deriv (f κ) t) t
        (fun κ _ => (hf κ t ht4).differentiableAt.hasDerivAt)
      exact (hg_d.sub hs_d).differentiableAt.differentiableWithinAt
    have hRs_deriv0 : deriv R_s 0 = deriv g 0 - ∑ κ ∈ s, deriv (f κ) 0 := by
      have h0_4 : (0 : ℂ) ∈ Metric.ball 0 (4 * η) := Metric.mem_ball_self h4η
      have hg_d := (hg_an 0 h0_4).differentiableAt.hasDerivAt
      have hs_d := hasDerivAt_finset_sum s f (fun κ => deriv (f κ) 0) 0
        (fun κ _ => (hf κ 0 h0_4).differentiableAt.hasDerivAt)
      exact (hg_d.sub hs_d).deriv
    have hRs_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ‖R_s t‖ ≤ (∑' κ, M κ) - ∑ κ ∈ s, M κ := by
      intro t ht
      have ht4 := hsub_4 ht
      have hf_sum_t : Summable (fun κ => f κ t) :=
        Summable.of_norm_bounded hM_sum (fun κ => hM κ t ht4)
      have hsplit_f := hf_sum_t.sum_add_tsum_subtype_compl s
      have hsplit_M := hM_sum.sum_add_tsum_subtype_compl s
      have hRs_eq : R_s t = ∑' x : {κ // κ ∉ s}, f x.1 t := by
        dsimp [R_s, g]; linear_combination -hsplit_f
      rw [hRs_eq]
      have hle := tsum_of_norm_bounded (hM_sum.subtype _).hasSum (fun x : {κ // κ ∉ s} => hM x.1 t ht4)
      dsimp only [Function.comp_def] at hle
      linarith [hsplit_M, hle]
    have hcauchy := norm_deriv_le_of_doubled_ball hη hRs_diff hRs_bound (Metric.mem_ball_self hη)
    rw [hRs_deriv0] at hcauchy
    have hM_diff_lt : (∑' κ, M κ) - ∑ κ ∈ s, M κ < ε * η := by
      rw [Real.dist_eq] at hs
      exact lt_of_le_of_lt (le_abs_self _) (by rwa [abs_sub_comm] at hs)
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖deriv g 0 - ∑ κ ∈ s, deriv (f κ) 0‖
        ≤ ((∑' κ, M κ) - ∑ κ ∈ s, M κ) / η := hcauchy
      _ < (ε * η) / η := div_lt_div_of_pos_right hM_diff_lt hη
      _ = ε := mul_div_cancel_right₀ ε hη.ne'
  exact ⟨hg_an, hd_sum, tendsto_nhds_unique htendsto hd_sum.hasSum⟩

lemma tsum_peel_coord {r : ℕ} (m : Fin r) (f : (Fin r → ℕ) → ℂ)
    (h0 : ∀ κ, κ m = 0 → f κ = 0) :
    (∑' κ, f (Function.update κ m (κ m + 1))) = ∑' κ, f κ := by
  let g : (Fin r → ℕ) → (Fin r → ℕ) := fun κ => Function.update κ m (κ m + 1)
  have hg_inj : Function.Injective g := by
    intro κ₁ κ₂ h
    funext i
    by_cases him : i = m
    · subst him
      have hm := congrFun h i
      simp only [g, Function.update_self] at hm
      omega
    · have hi := congrFun h i
      simpa only [g, Function.update_of_ne him] using hi
  have hsupp : Function.support f ⊆ Set.range g := by
    intro κ hκ
    have hm_ne : κ m ≠ 0 := fun hm0 => hκ (h0 κ hm0)
    refine ⟨Function.update κ m (κ m - 1), ?_⟩
    funext i
    by_cases him : i = m
    · subst him
      simp only [g, Function.update_self]
      omega
    · simp only [g, Function.update_of_ne him]
  exact hg_inj.tsum_eq hsupp

lemma chargeMonomial_mul_coord {r : ℕ} (ζ : Fin r → ℂ) (κ : Fin r → ℕ) (m : Fin r) :
    ζ m * chargeMonomial ζ κ = chargeMonomial ζ (Function.update κ m (κ m + 1)) := by
  classical
  unfold chargeMonomial
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ζ i ^ κ i) (Finset.mem_univ m),
    ← Finset.mul_prod_erase Finset.univ (fun i => ζ i ^ Function.update κ m (κ m + 1) i)
      (Finset.mem_univ m)]
  simp only [Function.update_self, pow_succ']
  have hrest : (∏ i ∈ Finset.univ.erase m, ζ i ^ κ i) =
      ∏ i ∈ Finset.univ.erase m, ζ i ^ Function.update κ m (κ m + 1) i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  ring

lemma chargeSeries_mul_coord {r : ℕ} (c : (Fin r → ℕ) → ℂ) (ζ : Fin r → ℂ) (m : Fin r) :
    ζ m * chargeSeries c ζ =
      chargeSeries (fun κ => if κ m = 0 then 0 else c (Function.update κ m (κ m - 1))) ζ := by
  unfold chargeSeries
  rw [← tsum_mul_left]
  let f : (Fin r → ℕ) → ℂ := fun κ =>
    (if κ m = 0 then 0 else c (Function.update κ m (κ m - 1))) * chargeMonomial ζ κ
  have hpeel := tsum_peel_coord m f (fun κ hκ0 => by simp [f, hκ0])
  rw [← hpeel]
  refine tsum_congr fun κ => ?_
  dsimp [f]
  simp only [Function.update_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self]
  rw [← chargeMonomial_mul_coord]
  ring

lemma deriv_chargeMonomial_coord {r : ℕ} (ζ : Fin r → ℂ) (κ : Fin r → ℕ) (m : Fin r) :
    deriv (fun t : ℂ => chargeMonomial (Function.update ζ m (ζ m + t)) κ) 0 =
      if κ m = 0 then 0
      else ((κ m : ℕ) : ℂ) * chargeMonomial ζ (Function.update κ m (κ m - 1)) := by
  classical
  let rest : ℂ := ∏ i ∈ Finset.univ.erase m, ζ i ^ κ i
  have hfun : (fun t : ℂ => chargeMonomial (Function.update ζ m (ζ m + t)) κ) =
      (fun t : ℂ => (ζ m + t) ^ κ m * rest) := by
    funext t
    unfold chargeMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]
  rcases Nat.eq_zero_or_pos (κ m) with h0 | hpos
  · simp [h0]
  · have hne : κ m ≠ 0 := hpos.ne'
    simp only [hne, ite_false]
    have h1 : HasDerivAt (fun t : ℂ => ζ m + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (ζ m)
    have h2 : HasDerivAt (fun t : ℂ => (ζ m + t) ^ κ m)
        (((κ m : ℕ) : ℂ) * (ζ m + 0) ^ (κ m - 1) * 1) 0 := h1.pow (κ m)
    have h3 : HasDerivAt (fun t : ℂ => (ζ m + t) ^ κ m * rest)
        ((((κ m : ℕ) : ℂ) * (ζ m + 0) ^ (κ m - 1) * 1) * rest) 0 := h2.mul_const rest
    rw [h3.deriv, add_zero, mul_one, mul_assoc]
    congr 1
    unfold chargeMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma chargeSeries_summable {r : ℕ} {c : (Fin r → ℕ) → ℂ} {ζ : Fin r → ℂ} {C R ρ : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hρR : ρ < R) (hζ : ζ ∈ Metric.ball 0 ρ)
    (hc : ∀ κ, ‖c κ‖ ≤ C / R ^ (∑ i, κ i)) :
    Summable (fun κ => c κ * chargeMonomial ζ κ) := by
  have hζ_lt : ‖ζ‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hρ0 : 0 ≤ ρ := (norm_nonneg ζ).trans hζ_lt.le
  have ht0 : 0 ≤ ρ / R := div_nonneg hρ0 hR.le
  have ht1 : ρ / R < 1 := (div_lt_one hR).mpr hρR
  have hgeom := (summable_geometric_multiIndex r ht0 ht1).1.mul_left C
  refine Summable.of_norm_bounded hgeom fun κ => ?_
  rw [norm_mul]
  have hmono := norm_chargeMonomial_le ζ κ fun i => (norm_le_pi_norm ζ i).trans hζ_lt.le
  calc ‖c κ‖ * ‖chargeMonomial ζ κ‖
      ≤ (C / R ^ (∑ i, κ i)) * ρ ^ (∑ i, κ i) :=
        mul_le_mul (hc κ) hmono (norm_nonneg _) (div_nonneg hC (pow_nonneg hR.le _))
    _ = C * (ρ / R) ^ (∑ i, κ i) := by rw [div_pow]; ring

lemma chargeSeries_add {r : ℕ} {c₁ c₂ : (Fin r → ℕ) → ℂ} {ζ : Fin r → ℂ}
    (hs₁ : Summable (fun κ => c₁ κ * chargeMonomial ζ κ))
    (hs₂ : Summable (fun κ => c₂ κ * chargeMonomial ζ κ)) :
    chargeSeries (fun κ => c₁ κ + c₂ κ) ζ = chargeSeries c₁ ζ + chargeSeries c₂ ζ := by
  unfold chargeSeries
  simp only [add_mul]
  exact hs₁.tsum_add hs₂

lemma chargeSeries_const_mul {r : ℕ} (a : ℂ) (c : (Fin r → ℕ) → ℂ) (ζ : Fin r → ℂ) :
    a * chargeSeries c ζ = chargeSeries (fun κ => a * c κ) ζ := by
  unfold chargeSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun κ => (mul_assoc _ _ _).symm

lemma chargeSeries_slice_w {a r : ℕ} {c : (Fin r → ℕ) → ComplexSpace a → ℂ}
    {U : Set (ComplexSpace a)} {w v_w : ComplexSpace a} {ζ : Fin r → ℂ} {η C R ρ : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hR : 0 < R) (hρR : ρ < R) (hζ : ζ ∈ Metric.ball 0 ρ)
    (hw_ball : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ U)
    (hc_an : ∀ κ, AnalyticOnNhd ℂ (c κ) U)
    (hc_bound : ∀ κ, ∀ w' ∈ U, ‖c κ w'‖ ≤ C / R ^ (∑ i, κ i)) :
    AnalyticOnNhd ℂ (fun t : ℂ => chargeSeries (fun κ => c κ (w + t • v_w)) ζ)
        (Metric.ball 0 (4 * η)) ∧
      deriv (fun t : ℂ => chargeSeries (fun κ => c κ (w + t • v_w)) ζ) 0 =
        chargeSeries (fun κ => fderiv ℂ (c κ) w v_w) ζ := by
  have hζ_lt : ‖ζ‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hρ0 : 0 ≤ ρ := (norm_nonneg ζ).trans hζ_lt.le
  have ht0 : 0 ≤ ρ / R := div_nonneg hρ0 hR.le
  have ht1 : ρ / R < 1 := (div_lt_one hR).mpr hρR
  let M : (Fin r → ℕ) → ℝ := fun κ => C * (ρ / R) ^ (∑ i, κ i)
  have hM_sum : Summable M := (summable_geometric_multiIndex r ht0 ht1).1.mul_left C
  let f : (Fin r → ℕ) → ℂ → ℂ := fun κ t => c κ (w + t • v_w) * chargeMonomial ζ κ
  have hf_an : ∀ κ, AnalyticOnNhd ℂ (f κ) (Metric.ball 0 (4 * η)) := by
    intro κ t ht
    have haff : AnalyticAt ℂ (fun u : ℂ => w + u • v_w) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hcomp : AnalyticAt ℂ (fun u : ℂ => c κ (w + u • v_w)) t :=
      AnalyticAt.comp (g := c κ) (f := fun u : ℂ => w + u • v_w)
        (hc_an κ (w + t • v_w) (hw_ball t ht)) haff
    exact hcomp.mul analyticAt_const
  have hf_M : ∀ κ, ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), ‖f κ t‖ ≤ M κ := by
    intro κ t ht
    dsimp [f, M]
    rw [norm_mul]
    have hmono := norm_chargeMonomial_le ζ κ fun i => (norm_le_pi_norm ζ i).trans hζ_lt.le
    calc ‖c κ (w + t • v_w)‖ * ‖chargeMonomial ζ κ‖
        ≤ (C / R ^ (∑ i, κ i)) * ρ ^ (∑ i, κ i) :=
          mul_le_mul (hc_bound κ _ (hw_ball t ht)) hmono (norm_nonneg _)
            (div_nonneg hC (pow_nonneg hR.le _))
      _ = C * (ρ / R) ^ (∑ i, κ i) := by rw [div_pow]; ring
  obtain ⟨hg_an, _, hg_deriv⟩ := analytic_and_deriv_tsum_ball hη hM_sum hf_an hf_M
  refine ⟨hg_an, ?_⟩
  change deriv (fun t : ℂ => ∑' κ, f κ t) 0 = ∑' κ, fderiv ℂ (c κ) w v_w * chargeMonomial ζ κ
  rw [hg_deriv]
  refine tsum_congr fun κ => ?_
  have hwU : w ∈ U := by simpa using hw_ball 0 (Metric.mem_ball_self (by positivity))
  have hc_diff : DifferentiableAt ℂ (c κ) w := (hc_an κ w hwU).differentiableAt
  have hslice_hd : HasDerivAt (fun t : ℂ => c κ (w + t • v_w)) (fderiv ℂ (c κ) w v_w) 0 := by
    rw [← deriv_comp_add_smul hc_diff]
    have haff : Differentiable ℂ (fun u : ℂ => w + u • v_w) :=
      (differentiable_id.smul_const v_w).const_add w
    have hdiff0 : DifferentiableAt ℂ (fun u : ℂ => c κ (w + u • v_w)) 0 := by
      have hc0 : DifferentiableAt ℂ (c κ) (w + (0 : ℂ) • v_w) := by simpa using hc_diff
      exact hc0.comp 0 (haff 0)
    exact hdiff0.hasDerivAt
  exact (hslice_hd.mul_const (chargeMonomial ζ κ)).deriv

lemma chargeSeries_slice_zeta {r : ℕ} {c : (Fin r → ℕ) → ℂ} {ζ : Fin r → ℂ} (m : Fin r)
    {η C R ρ : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hR : 0 < R) (hζ : ζ ∈ Metric.ball 0 ρ)
    (hη_margin : ρ + 4 * η < R) (hc_bound : ∀ κ, ‖c κ‖ ≤ C / R ^ (∑ i, κ i)) :
    AnalyticOnNhd ℂ (fun t : ℂ => chargeSeries c (Function.update ζ m (ζ m + t)))
        (Metric.ball 0 (4 * η)) ∧
      deriv (fun t : ℂ => chargeSeries c (Function.update ζ m (ζ m + t))) 0 =
        chargeSeries (fun κ => ((κ m + 1 : ℕ) : ℂ) * c (Function.update κ m (κ m + 1))) ζ := by
  have hζ_lt : ‖ζ‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  let ρ₁ : ℝ := ρ + 4 * η
  have hρ₁0 : 0 ≤ ρ₁ := by
    have : 0 ≤ ρ := (norm_nonneg ζ).trans hζ_lt.le
    dsimp [ρ₁]; positivity
  have ht0 : 0 ≤ ρ₁ / R := div_nonneg hρ₁0 hR.le
  have ht1 : ρ₁ / R < 1 := (div_lt_one hR).mpr hη_margin
  let M : (Fin r → ℕ) → ℝ := fun κ => C * (ρ₁ / R) ^ (∑ i, κ i)
  have hM_sum : Summable M := (summable_geometric_multiIndex r ht0 ht1).1.mul_left C
  let f : (Fin r → ℕ) → ℂ → ℂ := fun κ t =>
    c κ * chargeMonomial (Function.update ζ m (ζ m + t)) κ
  have hf_an : ∀ κ, AnalyticOnNhd ℂ (f κ) (Metric.ball 0 (4 * η)) := by
    intro κ t _
    dsimp [f]
    refine analyticAt_const.mul ?_
    unfold chargeMonomial
    refine Finset.analyticAt_fun_prod _ fun i _ => ?_
    by_cases him : i = m
    · subst him
      simp only [Function.update_self]
      exact (analyticAt_const.add analyticAt_id).pow _
    · simp only [Function.update_of_ne him]
      exact analyticAt_const
  have hf_M : ∀ κ, ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), ‖f κ t‖ ≤ M κ := by
    intro κ t ht
    have ht_lt : ‖t‖ < 4 * η := by simpa [Metric.mem_ball, dist_zero_right] using ht
    dsimp [f, M]
    rw [norm_mul]
    have hcoord : ∀ i, ‖Function.update ζ m (ζ m + t) i‖ ≤ ρ₁ := by
      intro i
      by_cases him : i = m
      · subst him
        simp only [Function.update_self]
        calc ‖ζ i + t‖ ≤ ‖ζ i‖ + ‖t‖ := norm_add_le _ _
          _ ≤ ‖ζ‖ + 4 * η := add_le_add (norm_le_pi_norm ζ i) ht_lt.le
          _ ≤ ρ + 4 * η := by linarith only [hζ_lt]
      · simp only [Function.update_of_ne him]
        exact (norm_le_pi_norm ζ i).trans (by dsimp [ρ₁]; linarith)
    have hmono := norm_chargeMonomial_le _ κ hcoord
    calc ‖c κ‖ * ‖chargeMonomial (Function.update ζ m (ζ m + t)) κ‖
        ≤ (C / R ^ (∑ i, κ i)) * ρ₁ ^ (∑ i, κ i) :=
          mul_le_mul (hc_bound κ) hmono (norm_nonneg _) (div_nonneg hC (pow_nonneg hR.le _))
      _ = C * (ρ₁ / R) ^ (∑ i, κ i) := by rw [div_pow]; ring
  obtain ⟨hg_an, _, hg_deriv⟩ := analytic_and_deriv_tsum_ball hη hM_sum hf_an hf_M
  refine ⟨hg_an, ?_⟩
  change deriv (fun t : ℂ => ∑' κ, f κ t) 0 =
    ∑' κ, (((κ m + 1 : ℕ) : ℂ) * c (Function.update κ m (κ m + 1))) * chargeMonomial ζ κ
  rw [hg_deriv]
  let term : (Fin r → ℕ) → ℂ := fun κ => deriv (f κ) 0
  have hterm_eq : ∀ κ, term κ =
      if κ m = 0 then 0
      else ((κ m : ℕ) : ℂ) * c κ * chargeMonomial ζ (Function.update κ m (κ m - 1)) := by
    intro κ
    dsimp [term, f]
    have hdiff_mono : DifferentiableAt ℂ
        (fun t : ℂ => chargeMonomial (Function.update ζ m (ζ m + t)) κ) 0 := by
      have han : AnalyticAt ℂ (fun t : ℂ => chargeMonomial (Function.update ζ m (ζ m + t)) κ) 0 := by
        unfold chargeMonomial
        refine Finset.analyticAt_fun_prod _ fun i _ => ?_
        by_cases him : i = m
        · subst him; simp only [Function.update_self]; exact (analyticAt_const.add analyticAt_id).pow _
        · simp only [Function.update_of_ne him]; exact analyticAt_const
      exact han.differentiableAt
    rw [(hdiff_mono.hasDerivAt.const_mul (c κ)).deriv, deriv_chargeMonomial_coord]
    split_ifs <;> ring
  have hpeel := tsum_peel_coord m term (fun κ hκ0 => by rw [hterm_eq]; simp [hκ0])
  rw [← hpeel]
  refine tsum_congr fun κ => ?_
  rw [hterm_eq]
  simp only [Function.update_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self]

lemma additiveWordJet_analytic {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) {F : ℂ → ℂ → ComplexSpace a → ℂ}
    {V : Set (ℂ × ℂ × ComplexSpace a)}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => additiveWordJet model F word p.1 p.2.1 p.2.2) V := by
  induction word with
  | nil => exact hF
  | cons j rest ih =>
    let v : ℂ × ℂ × ComplexSpace a :=
      (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        complexify (model.withoutClocks (Pi.single j (1 : ℝ))))
    exact (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd ih.fderiv

lemma hasDerivAt_finset_sum_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → E) (f' : ι → E)
    (x : ℂ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : E)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    have hfun : (fun y => f a y + ∑ i ∈ s, f i y) = (fun y => ∑ i ∈ insert a s, f i y) := by
      funext y; simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha]
    exact hfun ▸ hadd

lemma hasDerivAt_prodMk {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {f₁ : ℂ → E₁} {f₂ : ℂ → E₂} {v₁ : E₁} {v₂ : E₂} {t : ℂ}
    (hf₁ : HasDerivAt f₁ v₁ t) (hf₂ : HasDerivAt f₂ v₂ t) :
    HasDerivAt (fun s => (f₁ s, f₂ s)) (v₁, v₂) t := by
  simpa using (hf₁.hasFDerivAt.prodMk hf₂.hasFDerivAt).hasDerivAt

lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith

lemma pi_add_smul_single_eq_update {r : ℕ} (ζ : Fin r → ℂ) (i : Fin r) (t : ℂ) :
    ζ + t • Pi.single i (1 : ℂ) = Function.update ζ i (ζ i + t) := by
  funext l
  by_cases hli : l = i
  · subst hli; simp
  · simp [Pi.single_eq_of_ne hli, Function.update_of_ne hli]

lemma chargePower_zero (d : ℕ) (z : ℂ) : chargePower d 0 z = 1 := by
  simp [chargePower]

lemma chargePower_neg_d {d : ℕ} (hd : 0 < d) (z : ℂ) :
    chargePower d (-(d : ℤ)) z = z⁻¹ := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hexp : ((-(d : ℤ) : ℤ) : ℂ) / (d : ℂ) = -1 := by
    push_cast; exact div_eq_iff hd_ne |>.mpr (by ring)
  unfold chargePower
  rw [hexp, Complex.cpow_neg_one]

lemma chargePower_add {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) (j₁ j₂ : ℤ) :
    chargePower d (j₁ + j₂) z = chargePower d j₁ z * chargePower d j₂ z := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold chargePower
  have hexp : ((j₁ + j₂ : ℤ) : ℂ) / (d : ℂ) = (j₁ : ℂ) / (d : ℂ) + (j₂ : ℂ) / (d : ℂ) := by
    push_cast; exact add_div _ _ _
  rw [hexp, Complex.cpow_add _ _ hz]

lemma chargePower_sub_d {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    chargePower d (j - d) z = chargePower d j z * z⁻¹ := by
  have hsub : j - (d : ℤ) = j + -(d : ℤ) := sub_eq_add_neg _ _
  rw [hsub, chargePower_add hd hz, chargePower_neg_d hd]

lemma hasDerivAt_chargePower_slice {d : ℕ} (hd : 0 < d) (j : ℤ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (v : ℂ) :
    HasDerivAt (fun t : ℂ => chargePower d j (z + t * v))
      (((j : ℂ) / (d : ℂ)) * v * chargePower d (j - d) z) 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlin : HasDerivAt (fun t : ℂ => z + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add z
  have hz0 : z + (0 : ℂ) * v ∈ Complex.slitPlane := by simpa using hz
  have hcp := hlin.cpow_const (c := (j : ℂ) / (d : ℂ)) hz0
  unfold chargePower
  refine hcp.congr_deriv ?_
  have hexp : (j : ℂ) / (d : ℂ) - 1 = ((j - (d : ℤ) : ℤ) : ℂ) / (d : ℂ) := by
    field_simp [hd_ne]; push_cast; ring
  rw [zero_mul, add_zero, hexp]
  ring

lemma analyticAt_chargePower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hx : f x ∈ Complex.slitPlane)
    (d : ℕ) (j : ℤ) :
    AnalyticAt ℂ (fun y => chargePower d j (f y)) x :=
  hf.cpow analyticAt_const hx

lemma hasDerivAt_log_slice {z : ℂ} (hz : z ∈ Complex.slitPlane) (v : ℂ) :
    HasDerivAt (fun t : ℂ => Complex.log (z + t * v)) (v * z⁻¹) 0 := by
  have hlin : HasDerivAt (fun t : ℂ => z + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add z
  have hz0 : z + (0 : ℂ) * v ∈ Complex.slitPlane := by simpa using hz
  refine ((Complex.hasDerivAt_log hz0).comp (0 : ℂ) hlin).congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

lemma hasDerivAt_log_pow_slice {z : ℂ} (hz : z ∈ Complex.slitPlane) (v : ℂ) (e : ℕ) :
    HasDerivAt (fun t : ℂ => Complex.log (z + t * v) ^ e)
      ((e : ℂ) * v * z⁻¹ * Complex.log z ^ (e - 1)) 0 := by
  rcases e with _ | e'
  · simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  · have hp : HasDerivAt (fun t : ℂ => Complex.log (z + t * v) ^ (e' + 1))
        (((e' + 1 : ℕ) : ℂ) * Complex.log (z + (0 : ℂ) * v) ^ e' * (v * z⁻¹)) 0 :=
      HasDerivAt.pow (hasDerivAt_log_slice hz v) (e' + 1)
    refine hp.congr_deriv ?_
    simp only [zero_mul, add_zero, Nat.add_sub_cancel]
    ring

lemma hasDerivAt_inv_pow_slice {z : ℂ} (hz : z ≠ 0) (v : ℂ) (j : ℕ) :
    HasDerivAt (fun t : ℂ => (z + t * v)⁻¹ ^ j) (-(j : ℂ) * v * z⁻¹ ^ (j + 1)) 0 := by
  rcases j with _ | j'
  · simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  · have hlin : HasDerivAt (fun t : ℂ => z + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add z
    have hz0 : z + (0 : ℂ) * v ≠ 0 := by simpa using hz
    have hinv : HasDerivAt (fun t : ℂ => (z + t * v)⁻¹) (-v / (z + (0 : ℂ) * v) ^ 2) 0 :=
      hlin.inv hz0
    have hp : HasDerivAt (fun t : ℂ => (z + t * v)⁻¹ ^ (j' + 1))
        (((j' + 1 : ℕ) : ℂ) * (z + (0 : ℂ) * v)⁻¹ ^ j' * (-v / (z + (0 : ℂ) * v) ^ 2)) 0 :=
      HasDerivAt.pow hinv (j' + 1)
    refine hp.congr_deriv ?_
    simp only [zero_mul, add_zero, div_eq_mul_inv, ← inv_pow]
    rw [sq, pow_succ, pow_succ]
    ring

lemma hasDerivAt_chargeExp_slice (n : ℕ) (q Q v_q v_Q : ℂ) :
    HasDerivAt (fun t : ℂ => Complex.exp (-(n : ℂ) * ((Q + t * v_Q) - (q + t * v_q))))
      ((n : ℂ) * (v_q - v_Q) * Complex.exp (-(n : ℂ) * (Q - q))) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => Q + t * v_Q) v_Q 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v_Q).const_add Q
  have h2 : HasDerivAt (fun t : ℂ => q + t * v_q) v_q 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v_q).const_add q
  have h3 : HasDerivAt (fun t : ℂ => -(n : ℂ) * ((Q + t * v_Q) - (q + t * v_q)))
      (-(n : ℂ) * (v_Q - v_q)) 0 := (h1.sub h2).const_mul (-(n : ℂ))
  refine h3.cexp.congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

lemma chargePrefactor_mul_inv_q {d : ℕ} (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ)
    {q : ℂ} (hq : q ≠ 0) (Q : ℂ) :
    chargePrefactor d π q Q * q⁻¹ = chargePrefactor d (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q Q := by
  unfold chargePrefactor
  rw [chargePower_sub_d hd hq]
  ring

lemma chargePrefactor_mul_inv_Q {d : ℕ} (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ)
    (q : ℂ) {Q : ℂ} (hQ : Q ≠ 0) :
    chargePrefactor d π q Q * Q⁻¹ = chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q Q := by
  unfold chargePrefactor
  rw [chargePower_sub_d hd hQ]
  ring

lemma chargePrefactor_mul_q_neg_one {d : ℕ} (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ)
    {q : ℂ} (hq : q ≠ 0) (Q : ℂ) :
    chargePrefactor d π q Q * chargePower d (-1) q =
      chargePrefactor d (π.1 - 1, π.2.1, π.2.2.1, π.2.2.2) q Q := by
  unfold chargePrefactor
  have hsub : π.1 - 1 = π.1 + (-1 : ℤ) := sub_eq_add_neg _ _
  rw [hsub, chargePower_add hd hq]
  ring

lemma chargePrefactor_mul_Q_neg_one {d : ℕ} (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ)
    (q : ℂ) {Q : ℂ} (hQ : Q ≠ 0) :
    chargePrefactor d π q Q * chargePower d (-1) Q =
      chargePrefactor d (π.1, π.2.1 - 1, π.2.2.1, π.2.2.2) q Q := by
  unfold chargePrefactor
  have hsub : π.2.1 - 1 = π.2.1 + (-1 : ℤ) := sub_eq_add_neg _ _
  rw [hsub, chargePower_add hd hQ]
  ring

lemma hasDerivAt_chargePrefactor_slice {d : ℕ} (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ)
    {q Q : ℂ} (hq : q ∈ Complex.slitPlane) (hQ : Q ∈ Complex.slitPlane) (v_q v_Q : ℂ) :
    HasDerivAt (fun t : ℂ => chargePrefactor d π (q + t * v_q) (Q + t * v_Q))
      ((((π.1 : ℂ) / (d : ℂ)) * v_q) *
          chargePrefactor d (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q Q +
        (((π.2.1 : ℂ) / (d : ℂ)) * v_Q) *
          chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q Q +
        ((π.2.2.1 : ℂ) * v_q) *
          chargePrefactor d (π.1 - d, π.2.1, π.2.2.1 - 1, π.2.2.2) q Q +
        ((π.2.2.2 : ℂ) * v_Q) *
          chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2 - 1) q Q) 0 := by
  have hq_ne : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hQ_ne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ
  have h1 := hasDerivAt_chargePower_slice hd π.1 hq v_q
  have h2 := hasDerivAt_chargePower_slice hd π.2.1 hQ v_Q
  have h3 := hasDerivAt_log_pow_slice hq v_q π.2.2.1
  have h4 := hasDerivAt_log_pow_slice hQ v_Q π.2.2.2
  have hprod := ((h1.mul h2).mul h3).mul h4
  unfold chargePrefactor
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply, zero_mul, add_zero]
  rw [chargePower_sub_d hd hq_ne π.1, chargePower_sub_d hd hQ_ne π.2.1]
  ring

lemma analyticAt_chargePrefactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fQ : E → ℂ} {x : E} (hfq : AnalyticAt ℂ fq x) (hfQ : AnalyticAt ℂ fQ x)
    (hq : fq x ∈ Complex.slitPlane) (hQ : fQ x ∈ Complex.slitPlane)
    (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
    AnalyticAt ℂ (fun y => chargePrefactor d π (fq y) (fQ y)) x := by
  unfold chargePrefactor
  exact (((analyticAt_chargePower hfq hq d π.1).mul (analyticAt_chargePower hfQ hQ d π.2.1)).mul
    ((hfq.clog hq).pow π.2.2.1)).mul ((hfQ.clog hQ).pow π.2.2.2)

lemma chargeBoundedPrefactor_mul_inv_Q {d : ℕ} (hd : 0 < d) (π : ℤ × ℕ)
    {Q : ℂ} (hQ : Q ≠ 0) :
    chargeBoundedPrefactor d π Q * Q⁻¹ = chargeBoundedPrefactor d (π.1 - d, π.2) Q := by
  unfold chargeBoundedPrefactor
  rw [chargePower_sub_d hd hQ]
  ring

lemma hasDerivAt_chargeBoundedPrefactor_slice {d : ℕ} (hd : 0 < d) (π : ℤ × ℕ)
    {Q : ℂ} (hQ : Q ∈ Complex.slitPlane) (v_Q : ℂ) :
    HasDerivAt (fun t : ℂ => chargeBoundedPrefactor d π (Q + t * v_Q))
      ((((π.1 : ℂ) / (d : ℂ)) * v_Q) * chargeBoundedPrefactor d (π.1 - d, π.2) Q +
        ((π.2 : ℂ) * v_Q) * chargeBoundedPrefactor d (π.1 - d, π.2 - 1) Q) 0 := by
  have hQ_ne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ
  have h1 := hasDerivAt_chargePower_slice hd π.1 hQ v_Q
  have h2 := hasDerivAt_log_pow_slice hQ v_Q π.2
  have hprod := h1.mul h2
  unfold chargeBoundedPrefactor at hprod ⊢
  refine hprod.congr_deriv ?_
  simp only [zero_mul, add_zero]
  rw [chargePower_sub_d hd hQ_ne π.1]
  ring

lemma hasDerivAt_boundedMonomial_slice {d : ℕ} (hd : 0 < d) {Q : ℂ}
    (hQ : Q ∈ Complex.slitPlane) (v_Q : ℂ) (i j : ℕ) :
    HasDerivAt
      (fun t : ℂ =>
        chargePower d (-1) (Q + t * v_Q) ^ i *
          (chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q)) ^ j)
      (((-((i + j : ℕ) : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ *
          (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j) +
        if j = 0 then 0
        else ((j : ℂ) * v_Q) * Q⁻¹ *
          (chargePower d (-1) Q ^ (i + 1) * (chargePower d (-1) Q * Complex.log Q) ^ (j - 1))) 0 := by
  have hQ_ne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ
  have hu₀ : HasDerivAt (fun t : ℂ => chargePower d (-1) (Q + t * v_Q))
      (((-(1 : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ * chargePower d (-1) Q) 0 := by
    refine (hasDerivAt_chargePower_slice hd (-1) hQ v_Q).congr_deriv ?_
    rw [chargePower_sub_d hd hQ_ne (-1)]
    push_cast
    ring
  have hlog := hasDerivAt_log_slice hQ v_Q
  have hu₁ : HasDerivAt (fun t : ℂ => chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q))
      (((-(1 : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ * (chargePower d (-1) Q * Complex.log Q) +
        v_Q * Q⁻¹ * chargePower d (-1) Q) 0 := by
    refine (hu₀.mul hlog).congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
  have hpi : HasDerivAt (fun t : ℂ => chargePower d (-1) (Q + t * v_Q) ^ i)
      ((i : ℂ) * chargePower d (-1) (Q + (0 : ℂ) * v_Q) ^ (i - 1) *
        (((-(1 : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ * chargePower d (-1) Q)) 0 :=
    HasDerivAt.pow hu₀ i
  have hpj : HasDerivAt
      (fun t : ℂ => (chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q)) ^ j)
      ((j : ℂ) * (chargePower d (-1) (Q + (0 : ℂ) * v_Q) * Complex.log (Q + (0 : ℂ) * v_Q)) ^ (j - 1) *
        (((-(1 : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ * (chargePower d (-1) Q * Complex.log Q) +
          v_Q * Q⁻¹ * chargePower d (-1) Q)) 0 :=
    HasDerivAt.pow hu₁ j
  refine (hpi.mul hpj).congr_deriv ?_
  simp only [zero_mul, add_zero]
  rcases i with _ | i' <;> rcases j with _ | j'
  · simp
  · simp only [pow_zero, one_mul, Nat.zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ite_false, Nat.add_sub_cancel, pow_succ]
    push_cast; ring
  · simp only [pow_zero, mul_one, ite_true, add_zero, pow_succ]
    push_cast; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, pow_succ]
    push_cast; ring

lemma analyticAt_chargeArguments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fQ : E → ℂ} {x : E} (hfq : AnalyticAt ℂ fq x) (hfQ : AnalyticAt ℂ fQ x)
    (hq : fq x ∈ Complex.slitPlane) (hQ : fQ x ∈ Complex.slitPlane) (d : ℕ) :
    AnalyticAt ℂ (fun y => chargeArguments d (fq y) (fQ y)) x := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i
  · dsimp [chargeArguments]
    exact (analyticAt_chargePower hfq hq d 1).mul (analyticAt_chargePower hfQ hQ d (-1))
  · dsimp [chargeArguments]
    exact ((analyticAt_chargePower hfq hq d 1).mul (analyticAt_chargePower hfQ hQ d (-1))).mul
      ((hfQ.clog hQ).sub (hfq.clog hq))
  · dsimp [chargeArguments]
    exact (analyticAt_chargePower hfQ hQ d (-1)).mul (hfQ.clog hQ)
  · dsimp [chargeArguments]
    exact (analyticAt_chargePower hfQ hQ d (-1)).mul (hfq.clog hq)
  · dsimp [chargeArguments]
    exact (analyticAt_chargePower hfq hq d (-1)).mul (hfq.clog hq)

def chargeArgumentsDeriv (d : ℕ) (q Q v_q v_Q : ℂ) : Fin 5 → ℂ :=
  let ζ := chargeArguments d q Q
  ![(v_q / (d : ℂ)) * q⁻¹ * ζ 0 + (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 0,
    (v_q / (d : ℂ)) * q⁻¹ * ζ 1 + (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 1 +
      v_Q * Q⁻¹ * ζ 0 + (-v_q) * q⁻¹ * ζ 0,
    (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 2 + v_Q * Q⁻¹ * chargePower d (-1) Q,
    (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 3 + v_q * q⁻¹ * chargePower d (-1) Q,
    (-v_q / (d : ℂ)) * q⁻¹ * ζ 4 + v_q * q⁻¹ * chargePower d (-1) q]

lemma hasDerivAt_chargeArguments_slice {d : ℕ} (hd : 0 < d) {q Q : ℂ}
    (hq : q ∈ Complex.slitPlane) (hQ : Q ∈ Complex.slitPlane) (v_q v_Q : ℂ) (i : Fin 5) :
    HasDerivAt (fun t : ℂ => chargeArguments d (q + t * v_q) (Q + t * v_Q) i)
      (chargeArgumentsDeriv d q Q v_q v_Q i) 0 := by
  have hq_ne : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hQ_ne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ
  have hq1 : HasDerivAt (fun t : ℂ => chargePower d 1 (q + t * v_q))
      ((v_q / (d : ℂ)) * q⁻¹ * chargePower d 1 q) 0 := by
    refine (hasDerivAt_chargePower_slice hd 1 hq v_q).congr_deriv ?_
    rw [chargePower_sub_d hd hq_ne 1]; push_cast; ring
  have hqm1 : HasDerivAt (fun t : ℂ => chargePower d (-1) (q + t * v_q))
      ((-v_q / (d : ℂ)) * q⁻¹ * chargePower d (-1) q) 0 := by
    refine (hasDerivAt_chargePower_slice hd (-1) hq v_q).congr_deriv ?_
    rw [chargePower_sub_d hd hq_ne (-1)]; push_cast; ring
  have hQm1 : HasDerivAt (fun t : ℂ => chargePower d (-1) (Q + t * v_Q))
      ((-v_Q / (d : ℂ)) * Q⁻¹ * chargePower d (-1) Q) 0 := by
    refine (hasDerivAt_chargePower_slice hd (-1) hQ v_Q).congr_deriv ?_
    rw [chargePower_sub_d hd hQ_ne (-1)]; push_cast; ring
  have hlogq := hasDerivAt_log_slice hq v_q
  have hlogQ := hasDerivAt_log_slice hQ v_Q
  fin_cases i
  · dsimp [chargeArguments, chargeArgumentsDeriv]
    refine (hq1.mul hQm1).congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  · dsimp [chargeArguments, chargeArgumentsDeriv]
    have h12 : HasDerivAt
        (fun t : ℂ => chargePower d 1 (q + t * v_q) * chargePower d (-1) (Q + t * v_Q))
        (((v_q / (d : ℂ)) * q⁻¹ * chargePower d 1 q) * chargePower d (-1) Q +
          chargePower d 1 q * ((-v_Q / (d : ℂ)) * Q⁻¹ * chargePower d (-1) Q)) 0 := by
      refine (hq1.mul hQm1).congr_deriv ?_
      simp only [zero_mul, add_zero]
    have hsub_log : HasDerivAt
        (fun t : ℂ => Complex.log (Q + t * v_Q) - Complex.log (q + t * v_q))
        (v_Q * Q⁻¹ - v_q * q⁻¹) 0 := hlogQ.sub hlogq
    refine (h12.mul hsub_log).congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  · dsimp [chargeArguments, chargeArgumentsDeriv]
    refine (hQm1.mul hlogQ).congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  · dsimp [chargeArguments, chargeArgumentsDeriv]
    refine (hQm1.mul hlogq).congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  · dsimp [chargeArguments, chargeArgumentsDeriv]
    refine (hqm1.mul hlogq).congr_deriv ?_
    simp only [zero_mul, add_zero]; ring

lemma hasDerivAt_fringe_comp {a : ℕ}
    {G : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ} {q : ℂ} {ζ : Fin 5 → ℂ} {w : ComplexSpace a}
    (hG : DifferentiableAt ℂ G (q, ζ, w))
    {q_c : ℂ → ℂ} {v_q : ℂ} (hq0 : q_c 0 = q) (hq : HasDerivAt q_c v_q 0)
    {ζ_c : ℂ → Fin 5 → ℂ} {dζ : Fin 5 → ℂ} (hζ0 : ζ_c 0 = ζ)
    (hζ : ∀ i : Fin 5, HasDerivAt (fun t => ζ_c t i) (dζ i) 0)
    (v_w : ComplexSpace a) :
    HasDerivAt (fun t : ℂ => G (q_c t, ζ_c t, w + t • v_w))
      (fderiv ℂ G (q, ζ, w) (v_q, 0, 0) +
        (∑ i : Fin 5, dζ i * fderiv ℂ G (q, ζ, w) (0, Pi.single i 1, 0)) +
        fderiv ℂ G (q, ζ, w) (0, 0, v_w)) 0 := by
  have hζ_vec : HasDerivAt ζ_c (∑ i : Fin 5, dζ i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ)) 0 := by
    have hsum := hasDerivAt_finset_sum_vec Finset.univ
      (fun i t => ζ_c t i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ))
      (fun i => dζ i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ)) 0
      (fun i _ => (hζ i).smul_const (Pi.single i (1 : ℂ) : Fin 5 → ℂ))
    have hfun : (fun t => ∑ i : Fin 5, ζ_c t i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ)) = ζ_c := by
      funext t j
      simp [Finset.sum_apply, Pi.single_apply]
    rwa [hfun] at hsum
  have hw : HasDerivAt (fun t : ℂ => w + t • v_w) v_w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v_w).const_add w
  have hγ : HasDerivAt (fun t : ℂ => (q_c t, ζ_c t, w + t • v_w))
      (v_q, ∑ i : Fin 5, dζ i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ), v_w) 0 :=
    hasDerivAt_prodMk hq (hasDerivAt_prodMk hζ_vec hw)
  have hp0 : (q, ζ, w) = (q_c 0, ζ_c 0, w + (0 : ℂ) • v_w) := by
    simp [hq0, hζ0]
  have hcomp : HasDerivAt (G ∘ fun t : ℂ => (q_c t, ζ_c t, w + t • v_w))
      (fderiv ℂ G (q, ζ, w) (v_q, ∑ i : Fin 5, dζ i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ), v_w)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hG.hasFDerivAt hγ hp0
  refine hcomp.congr_deriv ?_
  let L := fderiv ℂ G (q, ζ, w)
  let Y : Fin 5 → ℂ := ∑ i : Fin 5, dζ i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ)
  let E_ζ : (Fin 5 → ℂ) →L[ℂ] ℂ × (Fin 5 → ℂ) × ComplexSpace a :=
    ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod (ContinuousLinearMap.id ℂ (Fin 5 → ℂ)) 0)
  have hsplit : ((v_q, Y, v_w) : ℂ × (Fin 5 → ℂ) × ComplexSpace a) =
      (v_q, 0, 0) + (0, Y, 0) + (0, 0, v_w) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hLY : L (0, Y, 0) = ∑ i : Fin 5, dζ i * L (0, Pi.single i 1, 0) := by
    change (L.comp E_ζ) (∑ i : Fin 5, dζ i • (Pi.single i (1 : ℂ) : Fin 5 → ℂ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  change L (v_q, Y, v_w) =
    L (v_q, 0, 0) + (∑ i : Fin 5, dζ i * L (0, Pi.single i 1, 0)) + L (0, 0, v_w)
  rw [hsplit, map_add, map_add, hLY]

lemma analyticAt_chargeFringeTerm {a : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fQ : E → ℂ} {fw : E → ComplexSpace a} {x : E}
    (hfq : AnalyticAt ℂ fq x) (hfQ : AnalyticAt ℂ fQ x) (hfw : AnalyticAt ℂ fw x)
    (hq_slit : fq x ∈ Complex.slitPlane) (hQ_slit : fQ x ∈ Complex.slitPlane)
    (d : ℕ) (prefactors : Finset (ℤ × ℤ × ℕ × ℕ))
    (fringe : ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (J : ℕ) (R : ℝ)
    (hfringe : ∀ π ∈ prefactors, ∀ j ∈ Finset.range J,
      AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe π j R p.1 p.2.1 p.2.2)
        (fq x, chargeArguments d (fq x) (fQ x), fw x)) :
    AnalyticAt ℂ
      (fun y => chargeFringeTerm d prefactors fringe J R (fq y) (fQ y) (fw y)) x := by
  have hQ_ne : fQ x ≠ 0 := Complex.slitPlane_ne_zero hQ_slit
  have harg := analyticAt_chargeArguments hfq hfQ hq_slit hQ_slit d
  have htuple : AnalyticAt ℂ (fun y => (fq y, chargeArguments d (fq y) (fQ y), fw y)) x :=
    hfq.prod (harg.prod hfw)
  unfold chargeFringeTerm
  refine Finset.analyticAt_fun_sum _ fun π hπ => ?_
  refine (analyticAt_chargePrefactor hfq hfQ hq_slit hQ_slit d π).mul ?_
  refine Finset.analyticAt_fun_sum _ fun j hj => ?_
  have hf_comp : AnalyticAt ℂ
      (fun y => fringe π j R (fq y) (chargeArguments d (fq y) (fQ y)) (fw y)) x :=
    AnalyticAt.comp (g := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe π j R p.1 p.2.1 p.2.2)
      (f := fun y => (fq y, chargeArguments d (fq y) (fQ y), fw y))
      (hfringe π hπ j hj) htuple
  exact hf_comp.mul ((hfQ.inv hQ_ne).pow j)

lemma analyticAt_chargeFringeSum {a : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fQ : E → ℂ} {fw : E → ComplexSpace a} {x : E}
    (hfq : AnalyticAt ℂ fq x) (hfQ : AnalyticAt ℂ fQ x) (hfw : AnalyticAt ℂ fw x)
    (hq_slit : fq x ∈ Complex.slitPlane) (hQ_slit : fQ x ∈ Complex.slitPlane)
    (d : ℕ) (prefactors : ℕ → Finset (ℤ × ℤ × ℕ × ℕ))
    (fringe : ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (K J : ℕ) (R : ℝ)
    (hfringe : ∀ n ∈ Finset.range (K + 1), ∀ π ∈ prefactors n, ∀ j ∈ Finset.range J,
      AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe n π j R p.1 p.2.1 p.2.2)
        (fq x, chargeArguments d (fq x) (fQ x), fw x)) :
    AnalyticAt ℂ
      (fun y => chargeFringeSum d prefactors fringe K J R (fq y) (fQ y) (fw y)) x := by
  unfold chargeFringeSum
  refine Finset.analyticAt_fun_sum _ fun n hn => ?_
  have hexp : AnalyticAt ℂ (fun y => Complex.exp (-(n : ℂ) * (fQ y - fq y))) x :=
    (analyticAt_const.mul (hfQ.sub hfq)).cexp'
  exact hexp.mul (analyticAt_chargeFringeTerm hfq hfQ hfw hq_slit hQ_slit d
    (prefactors n) (fringe n) J R (hfringe n hn))

lemma analyticAt_chargeBoundedTerm {a : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fQ : E → ℂ} {fw : E → ComplexSpace a} {x : E}
    (hfq : AnalyticAt ℂ fq x) (hfQ : AnalyticAt ℂ fQ x) (hfw : AnalyticAt ℂ fw x)
    (hQ_slit : fQ x ∈ Complex.slitPlane)
    (d N : ℕ) (prefactors : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hc : ∀ π ∈ prefactors, ∀ κ : Fin 2 → ℕ,
      AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (fq x, fw x)) :
    AnalyticAt ℂ (fun y => chargeBoundedTerm d N prefactors c (fq y) (fQ y) (fw y)) x := by
  have hqw : AnalyticAt ℂ (fun y => (fq y, fw y)) x := hfq.prod hfw
  have hu₀ : AnalyticAt ℂ (fun y => chargePower d (-1) (fQ y)) x :=
    analyticAt_chargePower hfQ hQ_slit d (-1)
  have hu₁ : AnalyticAt ℂ (fun y => chargePower d (-1) (fQ y) * Complex.log (fQ y)) x :=
    hu₀.mul (hfQ.clog hQ_slit)
  unfold chargeBoundedTerm
  refine Finset.analyticAt_fun_sum _ fun π hπ => ?_
  have hpref : AnalyticAt ℂ (fun y => chargeBoundedPrefactor d π (fQ y)) x :=
    (analyticAt_chargePower hfQ hQ_slit d π.1).mul ((hfQ.clog hQ_slit).pow π.2)
  refine hpref.mul (Finset.analyticAt_fun_sum _ fun i _ => ?_)
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  have hc_comp : AnalyticAt ℂ (fun y => c π ![i, j] (fq y) (fw y)) x :=
    AnalyticAt.comp (g := fun p : ℂ × ComplexSpace a => c π ![i, j] p.1 p.2)
      (f := fun y => (fq y, fw y)) (hc π hπ ![i, j]) hqw
  exact (hc_comp.mul (hu₀.pow i)).mul (hu₁.pow j)

lemma admissible_two_proportions {p A A' : ℝ} {J : ℕ}
    (hp : 0 < p) (hlo : (19 / 20) * A ≤ A') (hhi : A' ≤ (21 / 20) * A)
    (hJ1 : p * A ≤ 2 * (J : ℝ)) (hJ2 : (J : ℝ) ≤ p * A) :
    ((4 / 5 * p) * A' ≤ 2 * (J : ℝ) ∧ (J : ℝ) ≤ (4 / 5 * p) * A') ∨
      ((6 / 5 * p) * A' ≤ 2 * (J : ℝ) ∧ (J : ℝ) ≤ (6 / 5 * p) * A') := by
  have hp_lo : (19 / 20) * (p * A) ≤ p * A' := by
    have := mul_le_mul_of_nonneg_left hlo hp.le
    linarith
  have hp_hi : p * A' ≤ (21 / 20) * (p * A) := by
    have := mul_le_mul_of_nonneg_left hhi hp.le
    linarith
  by_cases hmid : (J : ℝ) ≤ (3 / 4) * (p * A)
  · left
    exact ⟨by linarith, by linarith⟩
  · right
    push Not at hmid
    exact ⟨by linarith, by linarith⟩

lemma gevrey_boundary_exp_bound {G p A : ℝ} (m : ℕ)
    (hA : 0 < A) (hG1 : 1 ≤ G) (hp : 0 < p) (hpG : p ≤ 1 / (2 * G))
    (hJ1 : p * A ≤ 2 * ((m + 1 : ℕ) : ℝ)) (hJ2 : ((m + 1 : ℕ) : ℝ) ≤ p * A) :
    G ^ m * (m : ℝ) * (m.factorial : ℝ) * A⁻¹ ^ (m + 1) ≤
      Real.exp (-((Real.log 2 / 2 * p) * A)) := by
  let J : ℕ := m + 1
  have hG0 : 0 < G := by positivity
  have hm_fac : (m : ℝ) * (m.factorial : ℝ) ≤ (J.factorial : ℝ) := by
    have hnat : m * m.factorial ≤ (m + 1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_succ m)
    exact_mod_cast hnat
  have hfac_pow : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by
    exact_mod_cast Nat.factorial_le_pow J
  have hJA : (J : ℝ) * A⁻¹ ≤ p := by
    rw [← div_eq_mul_inv, div_le_iff₀ hA]
    exact hJ2
  have hpow_p : (J : ℝ) ^ J * A⁻¹ ^ J ≤ p ^ J := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hJA J
  have hGm : G ^ m ≤ G ^ J := pow_le_pow_right₀ hG1 (Nat.le_succ m)
  have hGp : G * p ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hpG hG0.le
    have hcancel : G * (1 / (2 * G)) = 1 / 2 := by field_simp [hG0.ne']
    linarith
  have hhalf_exp : ((1 / 2 : ℝ)) ^ J = Real.exp (-((Real.log 2) * (J : ℝ))) := by
    have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [h2, ← Real.exp_nat_mul]
    ring_nf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_le : Real.exp (-((Real.log 2) * (J : ℝ))) ≤
      Real.exp (-((Real.log 2 / 2 * p) * A)) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hJ1 hlog2_pos.le
    linarith
  calc G ^ m * (m : ℝ) * (m.factorial : ℝ) * A⁻¹ ^ (m + 1)
      = G ^ m * ((m : ℝ) * (m.factorial : ℝ)) * A⁻¹ ^ J := by ring
    _ ≤ G ^ J * (J : ℝ) ^ J * A⁻¹ ^ J := by
        have h1 : G ^ m * ((m : ℝ) * (m.factorial : ℝ)) ≤ G ^ J * (J : ℝ) ^ J :=
          mul_le_mul hGm (hm_fac.trans hfac_pow) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = G ^ J * ((J : ℝ) ^ J * A⁻¹ ^ J) := by ring
    _ ≤ G ^ J * p ^ J := mul_le_mul_of_nonneg_left hpow_p (by positivity)
    _ = (G * p) ^ J := (mul_pow G p J).symm
    _ ≤ (1 / 2 : ℝ) ^ J := pow_le_pow_left₀ (by positivity) hGp J
    _ = Real.exp (-((Real.log 2) * (J : ℝ))) := hhalf_exp
    _ ≤ Real.exp (-((Real.log 2 / 2 * p) * A)) := hexp_le

lemma sum_embedTail (α : Fin 2 → ℕ) (κ' : Fin 3 → ℕ) :
    (∑ i : Fin 5, (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) i) =
      (α 0 + α 1) + ∑ m : Fin 3, κ' m := by
  simp [Fin.sum_univ_five, Fin.sum_univ_three]
  omega

lemma embedTail_apply_tail (α : Fin 2 → ℕ) (κ' : Fin 3 → ℕ) (m : Fin 3) :
    (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) ⟨m.val + 2, by omega⟩ = κ' m := by
  fin_cases m <;> rfl

lemma update_embedTail_tail (α : Fin 2 → ℕ) (κ' : Fin 3 → ℕ) (m : Fin 3) (v : ℕ) :
    Function.update (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) ⟨m.val + 2, by omega⟩ v =
      ![α 0, α 1, Function.update κ' m v 0, Function.update κ' m v 1,
        Function.update κ' m v 2] := by
  fin_cases m <;> (funext i; fin_cases i <;> rfl)

lemma chargeTail_update_tail (ζ : Fin 5 → ℂ) (m : Fin 3) (t : ℂ) :
    chargeTail (Function.update ζ ⟨m.val + 2, by omega⟩ (ζ ⟨m.val + 2, by omega⟩ + t)) =
      Function.update (chargeTail ζ) m (chargeTail ζ m + t) := by
  fin_cases m <;> (funext k; fin_cases k <;> rfl)

lemma chargeTail_update_head (ζ : Fin 5 → ℂ) (b : Fin 2) (v : ℂ) :
    chargeTail (Function.update ζ ⟨b.val, by omega⟩ v) = chargeTail ζ := by
  fin_cases b <;> (funext k; fin_cases k <;> rfl)

/-- Packaged kernel tuple `(fringe, formal, infinite)` for one `(upper, n, π)` together
with all eight analytic, Gevrey, anchor-retirement and formal-retirement estimates. -/
structure KernelPiece (a : ℕ) (radius : ℝ) (inner : Set ℂ)
    (room : Set (ComplexSpace a)) (spread : ℝ) where
  fringe : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  formal : ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ
  infinite : ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ
  fringe_analytic : ∀ j (R : ℝ),
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room}
  fringe_gevrey : ∃ G : ℝ, 0 < G ∧
    ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
        w ∈ room → ‖fringe j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)
  formal_analytic : ∀ jQ jq κ, AnalyticOnNhd ℂ (formal jQ jq κ) room
  formal_bound : ∃ G : ℝ, 0 < G ∧
    ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
      ‖formal jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)
  inner_formal : ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
      w ∈ room → ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖fringe jQ R q ζ w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ => formal jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  infinite_analytic : ∀ jQ α,
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => infinite jQ α p.1 p.2.1 p.2.2)
      (inner ×ˢ Metric.ball 0 radius ×ˢ room)
  infinite_anchor : ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
    0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 (radius / 2) →
      w ∈ room →
        ‖fringe jQ R q ζ w - chargeProfileSum N (infinite jQ) q ζ w‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)
  infinite_formal : ∀ (α : Fin 2 → ℕ), ∃ G proportion₀ : ℝ, 0 < G ∧
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ζ' ∈ Metric.ball 0 radius → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖infinite jQ α q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' => formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                ζ' * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))

abbrev KernelPiece.InnerFormalProp {a : ℕ} (radius : ℝ) (inner : Set ℂ)
    (room : Set (ComplexSpace a)) (spread : ℝ)
    (fringe : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (formal : ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ) : Prop :=
  ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
      w ∈ room → ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖fringe jQ R q ζ w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ => formal jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))

abbrev KernelPiece.InfiniteAnchorProp {a : ℕ} (radius : ℝ) (inner : Set ℂ)
    (room : Set (ComplexSpace a)) (spread : ℝ)
    (fringe : ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (infinite : ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ) : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
    0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 (radius / 2) →
      w ∈ room →
        ‖fringe jQ R q ζ w - chargeProfileSum N (infinite jQ) q ζ w‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)

abbrev KernelPiece.InfiniteFormalProp {a : ℕ} (radius : ℝ) (inner : Set ℂ)
    (room : Set (ComplexSpace a))
    (formal : ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ)
    (infinite : ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (α : Fin 2 → ℕ) : Prop :=
  ∃ G proportion₀ : ℝ, 0 < G ∧
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
      q ∈ inner → ζ' ∈ Metric.ball 0 radius → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖infinite jQ α q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' => formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                ζ' * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))

def KernelPiece.ofBase {a d : ℕ} {radius spread : ℝ}
    {clocks : Bool → Set (ℂ × ℂ)} {inner : Bool → Set ℂ} {room : Set (ComplexSpace a)}
    {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (B : AdditiveChargeDescriptionFull d radius clocks inner room spread F)
    (upper : Bool) (n : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
    KernelPiece a radius (inner upper) room spread where
  fringe := B.fringe upper n π
  formal := B.formal upper n π
  infinite := B.infinite upper n π
  fringe_analytic := B.fringe_analytic upper n π
  fringe_gevrey := B.fringe_gevrey upper n π
  formal_analytic := B.formal_analytic upper n π
  formal_bound := B.formal_bound upper n π
  inner_formal := B.inner_formal upper n π
  infinite_analytic := B.infinite_analytic upper n π
  infinite_anchor := B.infinite_anchor upper n π
  infinite_formal := B.infinite_formal upper n π

lemma pos_of_norm_lt_mul {q : ℂ} {s R : ℝ} (hs : 0 < s) (h : ‖q‖ < s * R) : 0 < R := by
  by_contra hle
  push Not at hle
  linarith [norm_nonneg q, mul_nonpos_of_nonneg_of_nonpos hs.le hle]

def KernelPiece.zero {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hr : 0 < radius) (hsp : 0 < spread) :
    KernelPiece a radius inner room spread where
  fringe _ _ _ _ _ := 0
  formal _ _ _ _ := 0
  infinite _ _ _ _ _ := 0
  fringe_analytic _ _ := analyticOnNhd_const
  fringe_gevrey := ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ => by simp only [norm_zero]; positivity⟩
  formal_analytic _ _ _ := analyticOnNhd_const
  formal_bound := ⟨1, one_pos, fun _ _ _ _ _ => by simp only [norm_zero]; positivity⟩
  inner_formal := ⟨1, 1, one_pos, one_pos, fun _ _ _ =>
    ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ => by
      simp only [chargeSeries, zero_mul, tsum_zero, Finset.sum_const_zero, sub_self, norm_zero]
      positivity⟩⟩
  infinite_analytic _ _ := analyticOnNhd_const
  infinite_anchor := ⟨1, one_pos, fun _ =>
    ⟨1, one_pos, fun _ R q _ _ _ hqR _ _ => by
      have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
      simp only [chargeProfileSum, zero_mul, Finset.sum_const_zero, sub_self, norm_zero]
      positivity⟩⟩
  infinite_formal _ := ⟨1, 1, one_pos, one_pos, fun _ _ _ =>
    ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ _ _ _ _ => by
      simp only [chargeSeries, zero_mul, tsum_zero, Finset.sum_const_zero, sub_self, norm_zero]
      positivity⟩⟩

lemma KernelPiece.formal_summable {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hr : 0 < radius)
    (P : KernelPiece a radius inner room spread) (jQ jq : ℕ)
    {ζ : Fin 5 → ℂ} (hζ : ζ ∈ Metric.ball 0 radius) {w : ComplexSpace a} (hw : w ∈ room) :
    Summable (fun κ => P.formal jQ jq κ w * chargeMonomial ζ κ) := by
  obtain ⟨G, hG, hfb⟩ := P.formal_bound
  exact chargeSeries_summable
    (by positivity : 0 ≤ G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
    (by positivity : 0 < 2 * radius) (by linarith : radius < 2 * radius) hζ
    (fun κ => hfb jQ jq κ w hw)

lemma KernelPiece.formal_tail_summable {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hr : 0 < radius)
    (P : KernelPiece a radius inner room spread) (jQ jq : ℕ) (α : Fin 2 → ℕ)
    {ζ' : Fin 3 → ℂ} (hζ' : ζ' ∈ Metric.ball 0 radius) {w : ComplexSpace a} (hw : w ∈ room) :
    Summable (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ' κ') := by
  obtain ⟨G, hG, hfb⟩ := P.formal_bound
  let C : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
    (2 * radius) ^ (α 0 + α 1)
  have hC : 0 ≤ C := by positivity
  refine chargeSeries_summable (C := C) hC (by positivity : 0 < 2 * radius)
    (by linarith : radius < 2 * radius) hζ' fun κ' => ?_
  have hb := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
  rw [sum_embedTail, pow_add (2 * radius), ← div_div] at hb
  exact hb

def KernelPiece.add {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hr : 0 < radius) (hsp : 0 < spread)
    (P₁ P₂ : KernelPiece a radius inner room spread) :
    KernelPiece a radius inner room spread where
  fringe j R q ζ w := P₁.fringe j R q ζ w + P₂.fringe j R q ζ w
  formal jQ jq κ w := P₁.formal jQ jq κ w + P₂.formal jQ jq κ w
  infinite jQ α q ζ' w := P₁.infinite jQ α q ζ' w + P₂.infinite jQ α q ζ' w
  fringe_analytic j R := (P₁.fringe_analytic j R).add (P₂.fringe_analytic j R)
  fringe_gevrey := by
    obtain ⟨G₁, hG₁, hb₁⟩ := P₁.fringe_gevrey
    obtain ⟨G₂, hG₂, hb₂⟩ := P₂.fringe_gevrey
    let M := max G₁ G₂
    have hM : 0 < M := lt_max_of_lt_left hG₁
    refine ⟨2 * M, by positivity, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have h1 := hb₁ j R q ζ w hq hqR hζ hw
    have h2 := hb₂ j R q ζ w hq hqR hζ hw
    have hG₁M : G₁ ^ (j + 1) ≤ M ^ (j + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂M : G₂ ^ (j + 1) ≤ M ^ (j + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith
    calc ‖P₁.fringe j R q ζ w + P₂.fringe j R q ζ w‖
        ≤ ‖P₁.fringe j R q ζ w‖ + ‖P₂.fringe j R q ζ w‖ := norm_add_le _ _
      _ ≤ (G₁ ^ (j + 1) + G₂ ^ (j + 1)) * (j.factorial : ℝ) := by linarith
      _ ≤ (2 * M ^ (j + 1)) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ ((2 : ℝ) ^ (j + 1) * M ^ (j + 1)) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow (by positivity))
            (Nat.cast_nonneg _)
      _ = (2 * M) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]
  formal_analytic jQ jq κ := (P₁.formal_analytic jQ jq κ).add (P₂.formal_analytic jQ jq κ)
  formal_bound := by
    obtain ⟨G₁, hG₁, hb₁⟩ := P₁.formal_bound
    obtain ⟨G₂, hG₂, hb₂⟩ := P₂.formal_bound
    let M := max G₁ G₂
    have hM : 0 < M := lt_max_of_lt_left hG₁
    refine ⟨2 * M, by positivity, fun jQ jq κ w hw => ?_⟩
    have h1 := hb₁ jQ jq κ w hw
    have h2 := hb₂ jQ jq κ w hw
    have hG₁M : G₁ ^ (jQ + jq + 1) ≤ M ^ (jQ + jq + 1) :=
      pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂M : G₂ ^ (jQ + jq + 1) ≤ M ^ (jQ + jq + 1) :=
      pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (jQ + jq + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (jQ + jq) := one_le_pow₀ (by norm_num); linarith
    have hfac_nn : 0 ≤ (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i) := by
      positivity
    calc ‖P₁.formal jQ jq κ w + P₂.formal jQ jq κ w‖
        ≤ ‖P₁.formal jQ jq κ w‖ + ‖P₂.formal jQ jq κ w‖ := norm_add_le _ _
      _ ≤ (G₁ ^ (jQ + jq + 1) + G₂ ^ (jQ + jq + 1)) *
            ((jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)) := by
          have : G₁ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
                (2 * radius) ^ (∑ i, κ i) +
              G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
                (2 * radius) ^ (∑ i, κ i) =
              (G₁ ^ (jQ + jq + 1) + G₂ ^ (jQ + jq + 1)) *
                ((jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)) := by ring
          linarith
      _ ≤ (2 * M) ^ (jQ + jq + 1) *
            ((jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)) := by
          refine mul_le_mul_of_nonneg_right ?_ hfac_nn
          calc G₁ ^ (jQ + jq + 1) + G₂ ^ (jQ + jq + 1)
              ≤ 2 * M ^ (jQ + jq + 1) := by linarith
            _ ≤ (2 : ℝ) ^ (jQ + jq + 1) * M ^ (jQ + jq + 1) :=
                mul_le_mul_of_nonneg_right h2pow (by positivity)
            _ = (2 * M) ^ (jQ + jq + 1) := (mul_pow _ _ _).symm
      _ = (2 * M) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by ring
  inner_formal := by
    obtain ⟨G₁, p₀₁, hG₁, hp₀₁, hif₁⟩ := P₁.inner_formal
    obtain ⟨G₂, p₀₂, hG₂, hp₀₂, hif₂⟩ := P₂.inner_formal
    refine ⟨max G₁ G₂, min p₀₁ p₀₂, lt_max_of_lt_left hG₁, lt_min hp₀₁ hp₀₂,
      fun p hp hp_le => ?_⟩
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif₁ p hp (hp_le.trans (min_le_left _ _))
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif₂ p hp (hp_le.trans (min_le_right _ _))
    let d := min d₁ d₂
    let G := max G₁ G₂
    refine ⟨d, C₁ + C₂, lt_min hd₁ hd₂, add_pos hC₁ hC₂,
      fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
    have hsum_eq : (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => P₁.formal jQ jq κ w + P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) =
        (∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₁.formal jQ jq κ w) ζ * q⁻¹ ^ jq) +
        (∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [chargeSeries_add (P₁.formal_summable hr jQ jq hζ hw) (P₂.formal_summable hr jQ jq hζ hw),
        add_mul]
    have hsplit : (P₁.fringe jQ R q ζ w + P₂.fringe jQ R q ζ w) -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ => P₁.formal jQ jq κ w + P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) =
        (P₁.fringe jQ R q ζ w -
          ∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₁.formal jQ jq κ w) ζ * q⁻¹ ^ jq) +
        (P₂.fringe jQ R q ζ w -
          ∑ jq ∈ Finset.range J, chargeSeries (fun κ => P₂.formal jQ jq κ w) ζ * q⁻¹ ^ jq) := by
      rw [hsum_eq]; ring
    rw [hsplit]
    have h1 := hb₁ jQ R q ζ w hq hqR hζ hw J hJ1 hJ2
    have h2 := hb₂ jQ R q ζ w hq hqR hζ hw J hJ1 hJ2
    have hexp₁ : Real.exp (-(d₁ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)))
    have hexp₂ : Real.exp (-(d₂ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)))
    have hG₁G : G₁ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂G : G₂ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have term₁ : C₁ * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)) ≤
        C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₁ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₁G hC₁.le) (Nat.cast_nonneg _)
    have term₂ : C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖)) ≤
        C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₂ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂G hC₂.le) (Nat.cast_nonneg _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          have : C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) +
              C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) =
              (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
          linarith
  infinite_analytic jQ α := (P₁.infinite_analytic jQ α).add (P₂.infinite_analytic jQ α)
  infinite_anchor := by
    obtain ⟨G₁, hG₁, ha₁⟩ := P₁.infinite_anchor
    obtain ⟨G₂, hG₂, ha₂⟩ := P₂.infinite_anchor
    let G := max G₁ G₂
    refine ⟨G, lt_max_of_lt_left hG₁, fun N => ?_⟩
    obtain ⟨C₁, hC₁, hb₁⟩ := ha₁ N
    obtain ⟨C₂, hC₂, hb₂⟩ := ha₂ N
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun jQ R q ζ w hq hqR hζ hw => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hprof : chargeProfileSum N (fun α q' ζ' w' =>
          P₁.infinite jQ α q' ζ' w' + P₂.infinite jQ α q' ζ' w') q ζ w =
        chargeProfileSum N (P₁.infinite jQ) q ζ w +
        chargeProfileSum N (P₂.infinite jQ) q ζ w := by
      unfold chargeProfileSum
      simp only [add_mul, Finset.sum_add_distrib]
    have hsplit : (P₁.fringe jQ R q ζ w + P₂.fringe jQ R q ζ w) -
          chargeProfileSum N (fun α q' ζ' w' =>
            P₁.infinite jQ α q' ζ' w' + P₂.infinite jQ α q' ζ' w') q ζ w =
        (P₁.fringe jQ R q ζ w - chargeProfileSum N (P₁.infinite jQ) q ζ w) +
        (P₂.fringe jQ R q ζ w - chargeProfileSum N (P₂.infinite jQ) q ζ w) := by
      rw [hprof]; ring
    rw [hsplit]
    have h1 := hb₁ jQ R q ζ w hq hqR hζ hw
    have h2 := hb₂ jQ R q ζ w hq hqR hζ hw
    have htail_nn : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N := by positivity
    have hG₁G : G₁ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂G : G₂ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have term₁ : C₁ * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) ≤
        C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₁G hC₁.le) (Nat.cast_nonneg _)
    have term₂ : C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) ≤
        C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂G hC₂.le) (Nat.cast_nonneg _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
          have : C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) +
              C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) =
              (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
                (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring
          linarith
  infinite_formal α := by
    obtain ⟨G₁, p₀₁, hG₁, hp₀₁, hif₁⟩ := P₁.infinite_formal α
    obtain ⟨G₂, p₀₂, hG₂, hp₀₂, hif₂⟩ := P₂.infinite_formal α
    refine ⟨max G₁ G₂, min p₀₁ p₀₂, lt_max_of_lt_left hG₁, lt_min hp₀₁ hp₀₂,
      fun p hp hp_le => ?_⟩
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif₁ p hp (hp_le.trans (min_le_left _ _))
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif₂ p hp (hp_le.trans (min_le_right _ _))
    let d := min d₁ d₂
    let G := max G₁ G₂
    refine ⟨d, C₁ + C₂, lt_min hd₁ hd₂, add_pos hC₁ hC₂,
      fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hsum_eq : (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' =>
            P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w +
            P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
        (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) +
        (∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [chargeSeries_add (P₁.formal_tail_summable hr jQ jq α hζ' hw)
        (P₂.formal_tail_summable hr jQ jq α hζ' hw), add_mul]
    have hsplit : (P₁.infinite jQ α q ζ' w + P₂.infinite jQ α q ζ' w) -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w +
              P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
        (P₁.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P₁.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) +
        (P₂.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P₂.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) := by
      rw [hsum_eq]; ring
    rw [hsplit]
    have h1 := hb₁ jQ q ζ' w hq hζ' hw J hJ1 hJ2
    have h2 := hb₂ jQ q ζ' w hq hζ' hw J hJ1 hJ2
    have hexp₁ : Real.exp (-(d₁ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)))
    have hexp₂ : Real.exp (-(d₂ * ‖q‖)) ≤ Real.exp (-(d * ‖q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)))
    have hG₁G : G₁ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₁.le (le_max_left _ _) _
    have hG₂G : G₂ ^ (jQ + 1) ≤ G ^ (jQ + 1) := pow_le_pow_left₀ hG₂.le (le_max_right _ _) _
    have term₁ : C₁ * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₁ * ‖q‖)) ≤
        C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₁ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₁G hC₁.le) (Nat.cast_nonneg _)
    have term₂ : C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d₂ * ‖q‖)) ≤
        C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
      refine mul_le_mul ?_ hexp₂ (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂G hC₂.le) (Nat.cast_nonneg _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          have : C₁ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) +
              C₂ * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) =
              (C₁ + C₂) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
          linarith

def KernelPiece.listSum {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hr : 0 < radius) (hsp : 0 < spread) :
    List (KernelPiece a radius inner room spread) → KernelPiece a radius inner room spread
  | [] => KernelPiece.zero hr hsp
  | P :: rest => KernelPiece.add hr hsp P (KernelPiece.listSum hr hsp rest)

lemma KernelPiece.listSum_fringe {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hr : 0 < radius) (hsp : 0 < spread)
    (L : List (KernelPiece a radius inner room spread))
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (KernelPiece.listSum hr hsp L).fringe j R q ζ w =
      (L.map (fun P => P.fringe j R q ζ w)).sum := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [KernelPiece.listSum, List.map_cons, List.sum_cons, ← ih]
    rfl

def KernelPiece.mono {a : ℕ} {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' : ℝ}
    (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (hsp' : 0 < spread') (hsp_le : spread' ≤ spread)
    (P : KernelPiece a radius inner room spread) :
    KernelPiece a radius' inner' room' spread' where
  fringe := P.fringe
  formal := P.formal
  infinite := P.infinite
  fringe_analytic j R := (P.fringe_analytic j R).mono fun p hp => by
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hp.2.1
    exact ⟨hin hp.1, hp.2.1.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le),
      Metric.ball_subset_ball hr_le hp.2.2.1, hrm hp.2.2.2⟩
  fringe_gevrey := by
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    refine ⟨G, hG, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hqR
    exact hb j R q ζ w (hin hq) (hqR.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le))
      (Metric.ball_subset_ball hr_le hζ) (hrm hw)
  formal_analytic jQ jq κ := (P.formal_analytic jQ jq κ).mono hrm
  formal_bound := by
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    refine ⟨G, hG, fun jQ jq κ w hw => (hb jQ jq κ w (hrm hw)).trans ?_⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  inner_formal := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, C, hd, hC, fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hqR
    exact hb jQ R q ζ w (hin hq) (hqR.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le))
      (Metric.ball_subset_ball hr_le hζ) (hrm hw) J hJ1 hJ2
  infinite_analytic jQ α := (P.infinite_analytic jQ α).mono
    (Set.prod_mono hin (Set.prod_mono (Metric.ball_subset_ball hr_le) hrm))
  infinite_anchor := by
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨C, hC, fun jQ R q ζ w hq hqR hζ hw => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp' hqR
    exact hb jQ R q ζ w (hin hq) (hqR.trans_le (mul_le_mul_of_nonneg_right hsp_le hR.le))
      (Metric.ball_subset_ball (by linarith) hζ) (hrm hw)
  infinite_formal α := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, C, hd, hC, fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    exact hb jQ q ζ' w (hin hq) (Metric.ball_subset_ball hr_le hζ') (hrm hw) J hJ1 hJ2

def KernelPiece.scale {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hsp : 0 < spread) (c₀ c₁ : ℂ)
    (P : KernelPiece a radius inner room spread) :
    KernelPiece a radius inner room spread where
  fringe j R q ζ w := (c₀ + c₁ * (j : ℂ)) * P.fringe j R q ζ w
  formal jQ jq κ w := (c₀ + c₁ * (jQ : ℂ)) * P.formal jQ jq κ w
  infinite jQ α q ζ' w := (c₀ + c₁ * (jQ : ℂ)) * P.infinite jQ α q ζ' w
  fringe_analytic j R := analyticOnNhd_const.mul (P.fringe_analytic j R)
  fringe_gevrey := by
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg c₀, norm_nonneg c₁]
    refine ⟨2 * M * G, by positivity, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have hsc : ‖c₀ + c₁ * (j : ℂ)‖ ≤ (2 * M) ^ (j + 1) := by
      calc ‖c₀ + c₁ * (j : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (j : ℝ) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((j + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        _ ≤ M ^ (j + 1) * (2 : ℝ) ^ (j + 1) := by
            refine mul_le_mul ?_ (nat_le_two_pow (j + 1)) (Nat.cast_nonneg _) (by positivity)
            exact le_self_pow₀ hM1 (Nat.succ_ne_zero j)
        _ = (2 * M) ^ (j + 1) := (mul_pow M 2 (j + 1)).symm.trans (by rw [mul_comm M 2])
    rw [norm_mul]
    calc ‖c₀ + c₁ * (j : ℂ)‖ * ‖P.fringe j R q ζ w‖
        ≤ (2 * M) ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul hsc (hb j R q ζ w hq hqR hζ hw) (norm_nonneg _) (by positivity)
      _ = ((2 * M) ^ (j + 1) * G ^ (j + 1)) * (j.factorial : ℝ) := by ring
      _ = (2 * M * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [← mul_pow]
  formal_analytic jQ jq κ := analyticOnNhd_const.mul (P.formal_analytic jQ jq κ)
  formal_bound := by
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg c₀, norm_nonneg c₁]
    have h2M1 : 1 ≤ 2 * M := by linarith
    refine ⟨2 * M * G, by positivity, fun jQ jq κ w hw => ?_⟩
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ (2 * M) ^ (jQ + jq + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M ^ (jQ + 1) * (2 : ℝ) ^ (jQ + 1) := by
            refine mul_le_mul (le_self_pow₀ hM1 (Nat.succ_ne_zero jQ))
              (nat_le_two_pow (jQ + 1)) (Nat.cast_nonneg _) (by positivity)
        _ = (2 * M) ^ (jQ + 1) := (mul_pow M 2 (jQ + 1)).symm.trans (by rw [mul_comm M 2])
        _ ≤ (2 * M) ^ (jQ + jq + 1) := pow_le_pow_right₀ h2M1 (by omega)
    rw [norm_mul]
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖P.formal jQ jq κ w‖
        ≤ (2 * M) ^ (jQ + jq + 1) *
            (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
              (2 * radius) ^ (∑ i, κ i)) :=
          mul_le_mul hsc (hb jQ jq κ w hw) (norm_nonneg _) (by positivity)
      _ = ((2 * M) ^ (jQ + jq + 1) * G ^ (jQ + jq + 1)) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by ring
      _ = (2 * M * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by rw [← mul_pow]
  inner_formal := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    refine ⟨2 * G, p₀, by positivity, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M * C, hd, by dsimp [M]; positivity, fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
    have hfactor : (c₀ + c₁ * (jQ : ℂ)) * P.fringe jQ R q ζ w -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ => (c₀ + c₁ * (jQ : ℂ)) * P.formal jQ jq κ w) ζ * q⁻¹ ^ jq) =
        (c₀ + c₁ * (jQ : ℂ)) * (P.fringe jQ R q ζ w -
          ∑ jq ∈ Finset.range J, chargeSeries (fun κ => P.formal jQ jq κ w) ζ * q⁻¹ ^ jq) := by
      simp_rw [← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ M * (2 : ℝ) ^ (jQ + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M * (2 : ℝ) ^ (jQ + 1) :=
            mul_le_mul_of_nonneg_left (nat_le_two_pow (jQ + 1)) (by dsimp [M]; positivity)
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖_‖
        ≤ (M * (2 : ℝ) ^ (jQ + 1)) *
            (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
          mul_le_mul hsc (hb jQ R q ζ w hq hqR hζ hw J hJ1 hJ2) (norm_nonneg _) (by positivity)
      _ = (M * C) * (2 * G) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          rw [mul_pow]; ring
  infinite_analytic jQ α := analyticOnNhd_const.mul (P.infinite_analytic jQ α)
  infinite_anchor := by
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    refine ⟨2 * G, by positivity, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨M * C, by dsimp [M]; positivity, fun jQ R q ζ w hq hqR hζ hw => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hfactor : (c₀ + c₁ * (jQ : ℂ)) * P.fringe jQ R q ζ w -
          chargeProfileSum N (fun α q' ζ' w' =>
            (c₀ + c₁ * (jQ : ℂ)) * P.infinite jQ α q' ζ' w') q ζ w =
        (c₀ + c₁ * (jQ : ℂ)) *
          (P.fringe jQ R q ζ w - chargeProfileSum N (P.infinite jQ) q ζ w) := by
      unfold chargeProfileSum
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ M * (2 : ℝ) ^ (jQ + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M * (2 : ℝ) ^ (jQ + 1) :=
            mul_le_mul_of_nonneg_left (nat_le_two_pow (jQ + 1)) (by dsimp [M]; positivity)
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖_‖
        ≤ (M * (2 : ℝ) ^ (jQ + 1)) *
            (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) :=
          mul_le_mul hsc (hb jQ R q ζ w hq hqR hζ hw) (norm_nonneg _) (by positivity)
      _ = (M * C) * (2 * G) ^ (jQ + 1) * (jQ.factorial : ℝ) *
            (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by rw [mul_pow]; ring
  infinite_formal α := by
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    let M : ℝ := 1 + ‖c₀‖ + ‖c₁‖
    refine ⟨2 * G, p₀, by positivity, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M * C, hd, by dsimp [M]; positivity, fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hfactor : (c₀ + c₁ * (jQ : ℂ)) * P.infinite jQ α q ζ' w -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              (c₀ + c₁ * (jQ : ℂ)) * P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
              ζ' * q⁻¹ ^ jq) =
        (c₀ + c₁ * (jQ : ℂ)) * (P.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
              ζ' * q⁻¹ ^ jq) := by
      simp_rw [← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hsc : ‖c₀ + c₁ * (jQ : ℂ)‖ ≤ M * (2 : ℝ) ^ (jQ + 1) := by
      calc ‖c₀ + c₁ * (jQ : ℂ)‖
          ≤ ‖c₀‖ + ‖c₁‖ * (jQ : ℝ) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
        _ ≤ M * ((jQ + 1 : ℕ) : ℝ) := by
            push_cast; dsimp [M]
            nlinarith [norm_nonneg c₀, norm_nonneg c₁, (Nat.cast_nonneg jQ : (0 : ℝ) ≤ jQ)]
        _ ≤ M * (2 : ℝ) ^ (jQ + 1) :=
            mul_le_mul_of_nonneg_left (nat_le_two_pow (jQ + 1)) (by dsimp [M]; positivity)
    calc ‖c₀ + c₁ * (jQ : ℂ)‖ * ‖_‖
        ≤ (M * (2 : ℝ) ^ (jQ + 1)) *
            (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
          mul_le_mul hsc (hb jQ q ζ' w hq hζ' hw J hJ1 hJ2) (norm_nonneg _) (by positivity)
      _ = (M * C) * (2 * G) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by
          rw [mul_pow]; ring

lemma derivW_mem {a : ℕ} {room room' : Set (ComplexSpace a)} {δ_w : ℝ}
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) {w : ComplexSpace a} (hw : w ∈ room')
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (4 * (δ_w / (8 * (‖v_w‖ + 1))))) :
    w + t • v_w ∈ room := by
  apply hroom w hw
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  have ht_lt : ‖t‖ < 4 * (δ_w / (8 * (‖v_w‖ + 1))) := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hv1 : 0 < ‖v_w‖ + 1 := by positivity
  calc ‖t‖ * ‖v_w‖ ≤ ‖t‖ * (‖v_w‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
    _ < (4 * (δ_w / (8 * (‖v_w‖ + 1)))) * (‖v_w‖ + 1) := mul_lt_mul_of_pos_right ht_lt hv1
    _ = δ_w / 2 := by field_simp [hv1.ne']; ring
    _ < δ_w := half_lt_self hδ_w

lemma derivW_inner_formal {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread δ_w : ℝ}
    (hr : 0 < radius) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : KernelPiece a radius inner room spread) :
    KernelPiece.InnerFormalProp radius inner room' spread
      (fun j R q ζ w =>
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, 0, v_w))
      (fun jQ jq κ w => fderiv ℂ (P.formal jQ jq κ) w v_w) := by
  let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
    fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
  obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
  refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
  obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
  refine ⟨d, C / η, hd, div_pos hC hη, fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
  have hser : ∀ jq : ℕ, AnalyticOnNhd ℂ
      (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ)
      (Metric.ball 0 (4 * η)) ∧
      deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ) 0 =
        chargeSeries (fun κ => fderiv ℂ (P.formal jQ jq κ) w v_w) ζ := fun jq =>
    chargeSeries_slice_w hη
      (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
      (by positivity : 0 < 2 * radius)
      (by linarith : radius < 2 * radius) hζ
      (hw_mem w hw) (fun κ => P.formal_analytic jQ jq κ) (fun κ w' hw' => hfb jQ jq κ w' hw')
  let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
  let g : ℂ → ℂ := fun t => P.fringe jQ R q ζ (w + t • v_w) -
    ∑ jq ∈ Finset.range J,
      chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ * q⁻¹ ^ jq
  have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.fringe jQ R q ζ (w + u • v_w))
        (fderiv ℂ G_fr (q, ζ, w + t • v_w) (0, 0, v_w)) t := by
    intro t ht
    have hd_fr : DifferentiableAt ℂ G_fr (q, ζ, w + t • v_w) :=
      (P.fringe_analytic jQ R (q, ζ, w + t • v_w)
        ⟨hq, hqR, hζ, hw_mem w hw t (hsub_2_4 ht)⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ, w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t ζ)
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
  have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
      AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ (w + u • v_w)) ζ * q⁻¹ ^ jq) t := fun t ht =>
    Finset.analyticAt_fun_sum _ fun jq _ => ((hser jq).1 t ht).mul analyticAt_const
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
    ((hfr_hd t ht).differentiableAt.sub
      (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
  have hderiv0 : deriv g 0 =
      fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w) -
        ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => fderiv ℂ (P.formal jQ jq κ) w v_w) ζ * q⁻¹ ^ jq := by
    have h1 : HasDerivAt (fun t : ℂ => P.fringe jQ R q ζ (w + t • v_w))
        (fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w)) 0 := by
      simpa using hfr_hd 0 h0_2
    have h2 := hasDerivAt_finset_sum (Finset.range J)
      (fun jq t => chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ * q⁻¹ ^ jq)
      (fun jq => chargeSeries (fun κ => fderiv ℂ (P.formal jQ jq κ) w v_w) ζ * q⁻¹ ^ jq) 0
      (fun jq _ => by
        have hd_s := ((hser jq).1 0 h0_4).differentiableAt.hasDerivAt
        rw [(hser jq).2] at hd_s
        exact hd_s.mul_const (q⁻¹ ^ jq))
    exact (h1.sub h2).deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb jQ R q ζ (w + t • v_w) hq hqR hζ (hw_mem w hw t (hsub_2_4 ht)) J hJ1 hJ2)
    (Metric.mem_ball_self hη)
  rw [hderiv0] at hcauchy
  calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η := hcauchy
    _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring

lemma derivW_infinite_anchor {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread δ_w : ℝ}
    (hr : 0 < radius) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : KernelPiece a radius inner room spread) :
    KernelPiece.InfiniteAnchorProp radius inner room' spread
      (fun j R q ζ w =>
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, 0, v_w))
      (fun jQ α q ζ' w =>
        fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
          (q, ζ', w) (0, 0, v_w)) := by
  let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
    fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨G, hG, ha⟩ := P.infinite_anchor
  refine ⟨G, hG, fun N => ?_⟩
  obtain ⟨C, hC, hb⟩ := ha N
  refine ⟨C / η, div_pos hC hη, fun jQ R q ζ w hq hqR hζ hw => ?_⟩
  have hζ_r : ζ ∈ Metric.ball 0 radius :=
    Metric.ball_subset_ball (half_le_self hr.le) hζ
  have htail_r : chargeTail ζ ∈ Metric.ball 0 radius := by
    rw [Metric.mem_ball, dist_zero_right] at hζ_r ⊢
    refine (pi_norm_lt_iff hr).mpr fun m => ?_
    fin_cases m <;> exact (norm_le_pi_norm ζ _).trans_lt hζ_r
  let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun p => P.fringe jQ R p.1 p.2.1 p.2.2
  let G_inf : (Fin 2 → ℕ) → ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
    fun α p => P.infinite jQ α p.1 p.2.1 p.2.2
  let g : ℂ → ℂ := fun t => P.fringe jQ R q ζ (w + t • v_w) -
    chargeProfileSum N (P.infinite jQ) q ζ (w + t • v_w)
  have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.fringe jQ R q ζ (w + u • v_w))
        (fderiv ℂ G_fr (q, ζ, w + t • v_w) (0, 0, v_w)) t := by
    intro t ht
    have hd_fr : DifferentiableAt ℂ G_fr (q, ζ, w + t • v_w) :=
      (P.fringe_analytic jQ R (q, ζ, w + t • v_w)
        ⟨hq, hqR, hζ_r, hw_mem w hw t (hsub_2_4 ht)⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ, w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t ζ)
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
  have hinf_hd : ∀ α : Fin 2 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.infinite jQ α q (chargeTail ζ) (w + u • v_w))
        (fderiv ℂ (G_inf α) (q, chargeTail ζ, w + t • v_w) (0, 0, v_w)) t := by
    intro α t ht
    have hd_inf : DifferentiableAt ℂ (G_inf α) (q, chargeTail ζ, w + t • v_w) :=
      (P.infinite_analytic jQ α (q, chargeTail ζ, w + t • v_w)
        ⟨hq, htail_r, hw_mem w hw t (hsub_2_4 ht)⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, chargeTail ζ, w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t (chargeTail ζ))
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
  have hprof_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q ζ (w + u • v_w))
        (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
          fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ, w + t • v_w) (0, 0, v_w) *
            ζ 0 ^ a₀ * ζ 1 ^ a₁) t := by
    intro t ht
    unfold chargeProfileSum
    refine hasDerivAt_finset_sum _ _ _ t fun a₀ _ => ?_
    refine hasDerivAt_finset_sum _ _ _ t fun a₁ _ => ?_
    exact ((hinf_hd ![a₀, a₁] t ht).mul_const (ζ 0 ^ a₀)).mul_const (ζ 1 ^ a₁)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
    fun t ht => ((hfr_hd t ht).sub (hprof_hd t ht)).differentiableAt.differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hg_deriv0 : deriv g 0 =
      fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w) -
        chargeProfileSum N (fun α q' ζ' w' =>
          fderiv ℂ (G_inf α) (q', ζ', w') (0, 0, v_w)) q ζ w := by
    have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q ζ (w + u • v_w))
        (fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w)) 0 := by
      simpa using hfr_hd 0 h0_2
    have h2 : HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q ζ (w + u • v_w))
        (chargeProfileSum N (fun α q' ζ' w' =>
          fderiv ℂ (G_inf α) (q', ζ', w') (0, 0, v_w)) q ζ w) 0 := by
      simpa [chargeProfileSum] using hprof_hd 0 h0_2
    exact (h1.sub h2).deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb jQ R q ζ (w + t • v_w) hq hqR hζ (hw_mem w hw t (hsub_2_4 ht)))
    (Metric.mem_ball_self hη)
  rw [hg_deriv0] at hcauchy
  calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
        (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) / η := hcauchy
    _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
        (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring

lemma derivW_infinite_formal {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread δ_w : ℝ}
    (hr : 0 < radius) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : KernelPiece a radius inner room spread) (α : Fin 2 → ℕ) :
    KernelPiece.InfiniteFormalProp radius inner room'
      (fun jQ jq κ w => fderiv ℂ (P.formal jQ jq κ) w v_w)
      (fun jQ α q ζ' w =>
        fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
          (q, ζ', w) (0, 0, v_w)) α := by
  let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
    fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
  obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
  refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
  obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
  refine ⟨d, C / η, hd, div_pos hC hη, fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
  have hser : ∀ jq : ℕ, AnalyticOnNhd ℂ
      (fun t : ℂ => chargeSeries
        (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ')
      (Metric.ball 0 (4 * η)) ∧
      deriv (fun t : ℂ => chargeSeries
        (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ') 0 =
        chargeSeries
          (fun κ' => fderiv ℂ (P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2]) w v_w) ζ' := by
    intro jq
    let C_ser : ℝ := G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
      (2 * radius) ^ (α 0 + α 1)
    refine chargeSeries_slice_w (C := C_ser) hη (by dsimp [C_ser]; positivity)
      (by positivity : 0 < 2 * radius) (by linarith : radius < 2 * radius) hζ'
      (hw_mem w hw) (fun κ' => P.formal_analytic jQ jq _) fun κ' w' hw' => ?_
    have h := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w' hw'
    rw [sum_embedTail, pow_add (2 * radius), ← div_div] at h
    exact h
  let G_inf : ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
    fun p => P.infinite jQ α p.1 p.2.1 p.2.2
  let g : ℂ → ℂ := fun t => P.infinite jQ α q ζ' (w + t • v_w) -
    ∑ jq ∈ Finset.range J,
      chargeSeries (fun κ' =>
        P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ' * q⁻¹ ^ jq
  have hinf_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.infinite jQ α q ζ' (w + u • v_w))
        (fderiv ℂ G_inf (q, ζ', w + t • v_w) (0, 0, v_w)) t := by
    intro t ht
    have hd_inf : DifferentiableAt ℂ G_inf (q, ζ', w + t • v_w) :=
      (P.infinite_analytic jQ α (q, ζ', w + t • v_w)
        ⟨hq, hζ', hw_mem w hw t (hsub_2_4 ht)⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ', w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t ζ')
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
  have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
      AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ' =>
          P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + u • v_w)) ζ' * q⁻¹ ^ jq) t :=
    fun t ht => Finset.analyticAt_fun_sum _ fun jq _ => ((hser jq).1 t ht).mul analyticAt_const
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
    ((hinf_hd t ht).differentiableAt.sub
      (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
  have hderiv0 : deriv g 0 =
      fderiv ℂ G_inf (q, ζ', w) (0, 0, v_w) -
        ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' =>
            fderiv ℂ (P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2]) w v_w) ζ' * q⁻¹ ^ jq := by
    have h1 : HasDerivAt (fun t : ℂ => P.infinite jQ α q ζ' (w + t • v_w))
        (fderiv ℂ G_inf (q, ζ', w) (0, 0, v_w)) 0 := by
      simpa using hinf_hd 0 h0_2
    have h2 := hasDerivAt_finset_sum (Finset.range J)
      (fun jq t => chargeSeries
        (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ' * q⁻¹ ^ jq)
      (fun jq => chargeSeries
        (fun κ' => fderiv ℂ (P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2]) w v_w) ζ' * q⁻¹ ^ jq) 0
      (fun jq _ => by
        have hd_s := ((hser jq).1 0 h0_4).differentiableAt.hasDerivAt
        rw [(hser jq).2] at hd_s
        exact hd_s.mul_const (q⁻¹ ^ jq))
    exact (h1.sub h2).deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb jQ q ζ' (w + t • v_w) hq hζ' (hw_mem w hw t (hsub_2_4 ht)) J hJ1 hJ2)
    (Metric.mem_ball_self hη)
  rw [hderiv0] at hcauchy
  calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η := hcauchy
    _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring

def KernelPiece.derivW {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread δ_w : ℝ}
    (hr : 0 < radius) (_hsp : 0 < spread) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : KernelPiece a radius inner room spread) :
    KernelPiece a radius inner room' spread where
  fringe j R q ζ w :=
    fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (q, ζ, w) (0, 0, v_w)
  formal jQ jq κ w := fderiv ℂ (P.formal jQ jq κ) w v_w
  infinite jQ α q ζ' w :=
    fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
      (q, ζ', w) (0, 0, v_w)
  fringe_analytic j R :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (0 : Fin 5 → ℂ), v_w)).comp_analyticOnNhd
      (P.fringe_analytic j R).fderiv).mono
      (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hroom p.2.2 hp.2.2.2 (Metric.mem_ball_self hδ_w)⟩)
  fringe_gevrey := by
    let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
      fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let K : ℝ := max 1 (1 / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have hfd := norm_fderiv_apply_le_of_ball
      (G := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (p := (q, ζ, w)) (v := (0, 0, v_w)) hη
      (fun t ht => (P.fringe_analytic j R ((q, ζ, w) + t • ((0 : ℂ), (0 : Fin 5 → ℂ), v_w))
        ⟨by simpa using hq, by simpa using hqR, by simpa using hζ,
          by simpa using hw_mem w hw t (hsub_2_4 ht)⟩).differentiableAt)
      (fun t ht => hb j R _ _ _ (by simpa using hq) (by simpa using hqR)
        (by simpa using hζ) (by simpa using hw_mem w hw t (hsub_2_4 ht)))
    calc ‖_‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) / η := hfd
      _ = (1 / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (1 / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ :=
    ((ContinuousLinearMap.apply ℂ ℂ v_w).comp_analyticOnNhd
      (P.formal_analytic jQ jq κ).fderiv).mono
      (fun w hw => hroom w hw (Metric.mem_ball_self hδ_w))
  formal_bound := by
    let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
      fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K : ℝ := max 1 (1 / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    have hfd := norm_fderiv_apply_le_of_ball (G := P.formal jQ jq κ) (p := w) (v := v_w) hη
      (fun t ht =>
        (P.formal_analytic jQ jq κ (w + t • v_w) (hw_mem w hw t (hsub_2_4 ht))).differentiableAt)
      (fun t ht => hb jQ jq κ _ (hw_mem w hw t (hsub_2_4 ht)))
    calc ‖fderiv ℂ (P.formal jQ jq κ) w v_w‖
        ≤ (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i)) / η := hfd
      _ = (1 / η) * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i)) := by ring
      _ ≤ K ^ (jQ + jq + 1) * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (1 / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
      _ = (K * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by rw [mul_pow]; ring
  inner_formal := derivW_inner_formal hr hδ_w hroom v_w P
  infinite_analytic jQ α :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (0 : Fin 3 → ℂ), v_w)).comp_analyticOnNhd
      (P.infinite_analytic jQ α).fderiv).mono
      (Set.prod_mono Subset.rfl
        (Set.prod_mono Subset.rfl (fun w hw => hroom w hw (Metric.mem_ball_self hδ_w))))
  infinite_anchor := derivW_infinite_anchor hr hδ_w hroom v_w P
  infinite_formal α := derivW_infinite_formal hr hδ_w hroom v_w P α

lemma norm_chargeSeries_of_half_ball {r : ℕ} {c : (Fin r → ℕ) → ℂ} {ζ : Fin r → ℂ}
    {C radius : ℝ} (hr : 0 < radius) (hC : 0 ≤ C) (hζ : ζ ∈ Metric.ball 0 radius)
    (hc : ∀ κ, ‖c κ‖ ≤ C / (2 * radius) ^ (∑ i, κ i)) :
    ‖chargeSeries c ζ‖ ≤ (2 : ℝ) ^ r * C := by
  have hζ_lt : ‖ζ‖ < radius := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hgeom := summable_geometric_multiIndex r (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hterm : ∀ κ, ‖c κ * chargeMonomial ζ κ‖ ≤ C * (1 / 2 : ℝ) ^ (∑ i, κ i) := by
    intro κ
    rw [norm_mul]
    have hmono := norm_chargeMonomial_le ζ κ fun i => (norm_le_pi_norm ζ i).trans hζ_lt.le
    calc ‖c κ‖ * ‖chargeMonomial ζ κ‖
        ≤ (C / (2 * radius) ^ (∑ i, κ i)) * radius ^ (∑ i, κ i) :=
          mul_le_mul (hc κ) hmono (norm_nonneg _) (by positivity)
      _ = C * (radius / (2 * radius)) ^ (∑ i, κ i) := by rw [div_pow]; ring
      _ = C * (1 / 2 : ℝ) ^ (∑ i, κ i) := by
          have hdiv : radius / (2 * radius) = (1 / 2 : ℝ) := by field_simp [hr.ne']
          rw [hdiv]
  have h2 : ((1 - (1 / 2 : ℝ))⁻¹) = 2 := by norm_num
  have hsum_le : (∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) ≤ (2 : ℝ) ^ r := by
    simpa only [h2] using hgeom.2
  unfold chargeSeries
  calc ‖∑' κ, c κ * chargeMonomial ζ κ‖
      ≤ C * ∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i) :=
        tsum_of_norm_bounded (hgeom.1.hasSum.mul_left C) hterm
    _ ≤ C * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hsum_le hC
    _ = (2 : ℝ) ^ r * C := mul_comm _ _

def derivInnerEta (spread spread' δ_in : ℝ) (v_q : ℂ) : ℝ :=
  min (min δ_in ((spread - spread') / (2 * spread')) / 4) (1 / 40) / (‖v_q‖ + 1)

lemma derivInnerEta_pos {spread spread' δ_in : ℝ}
    (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in) (v_q : ℂ) :
    0 < derivInnerEta spread spread' δ_in v_q := by
  unfold derivInnerEta
  have hδ_q : 0 < min δ_in ((spread - spread') / (2 * spread')) :=
    lt_min hδ_in (div_pos (sub_pos.mpr hsp_lt) (by positivity))
  exact div_pos (lt_min (by positivity) (by norm_num)) (by positivity)

lemma derivInner_tv_lt {spread spread' δ_in : ℝ} (v_q : ℂ)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (2 * derivInnerEta spread spread' δ_in v_q)) :
    ‖t * v_q‖ < min (min δ_in ((spread - spread') / (2 * spread')) / 2) (1 / 20) := by
  let δ_q : ℝ := min δ_in ((spread - spread') / (2 * spread'))
  let η : ℝ := derivInnerEta spread spread' δ_in v_q
  have ht_lt : ‖t‖ < 2 * η := by simpa [Metric.mem_ball, dist_zero_right, η] using ht
  have hv1 : 0 < ‖v_q‖ + 1 := by positivity
  rw [norm_mul]
  calc ‖t‖ * ‖v_q‖ ≤ ‖t‖ * (‖v_q‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
    _ < (2 * η) * (‖v_q‖ + 1) := mul_lt_mul_of_pos_right ht_lt hv1
    _ = 2 * min (δ_q / 4) (1 / 40) := by
        dsimp [η, derivInnerEta, δ_q]; field_simp [hv1.ne']
    _ = min (δ_q / 2) (1 / 20) := by
        rcases le_total (δ_q / 4) (1 / 40) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]; ring
        · rw [min_eq_right h, min_eq_right (by linarith)]; ring

lemma derivInner_mem {inner inner' : Set ℂ} {spread spread' δ_in : ℝ}
    (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in)
    (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖) (v_q : ℂ)
    {q : ℂ} (hq : q ∈ inner')
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (2 * derivInnerEta spread spread' δ_in v_q)) :
    q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
      ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 := by
  let δ_q : ℝ := min δ_in ((spread - spread') / (2 * spread'))
  have hδ_q : 0 < δ_q := lt_min hδ_in (div_pos (sub_pos.mpr hsp_lt) (by positivity))
  have htv : ‖t * v_q‖ < min (δ_q / 2) (1 / 20) :=
    derivInner_tv_lt v_q ht
  have htv_δ : ‖t * v_q‖ < δ_in := by
    have h1 : ‖t * v_q‖ < δ_q / 2 := lt_of_lt_of_le htv (min_le_left _ _)
    have h2 : δ_q ≤ δ_in := min_le_left _ _
    linarith
  have hmem_in : q + t * v_q ∈ inner := by
    apply hin_ball q hq
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact htv_δ
  have h1q : 1 < ‖q‖ := hin_gt q hq
  have htv_q : ‖t * v_q‖ < (1 / 20) * ‖q‖ :=
    (lt_of_lt_of_le htv (min_le_right _ _)).trans (by linarith)
  have hlo : (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ := by
    have htri : ‖q‖ ≤ ‖q + t * v_q‖ + ‖t * v_q‖ := by
      simpa using norm_sub_le (q + t * v_q) (t * v_q)
    linarith
  have hhi : ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ := by
    have htri := norm_add_le q (t * v_q)
    linarith
  have hne : q + t * v_q ≠ 0 := norm_pos_iff.mp (by linarith)
  exact ⟨hmem_in, hlo, hhi, hne⟩

lemma derivInner_R_mem {inner' : Set ℂ} {spread spread' δ_in : ℝ}
    (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖) (v_q : ℂ)
    {q : ℂ} (hq : q ∈ inner') {R : ℝ} (hqR : ‖q‖ < spread' * R)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (2 * derivInnerEta spread spread' δ_in v_q)) :
    ‖q + t * v_q‖ < spread * R := by
  let δ_q : ℝ := min δ_in ((spread - spread') / (2 * spread'))
  have hδ_q : 0 < δ_q := lt_min hδ_in (div_pos (sub_pos.mpr hsp_lt) (by positivity))
  have h1R : 1 < spread' * R := (hin_gt q hq).trans hqR
  have hR_lb : 1 / spread' < R := (div_lt_iff₀ hsp').mpr (by linarith)
  have hδ_lt : δ_q < (spread - spread') * R := by
    calc δ_q ≤ (spread - spread') / (2 * spread') := min_le_right _ _
      _ < (spread - spread') * (1 / spread') := by
          have hsub_pos : 0 < spread - spread' := sub_pos.mpr hsp_lt
          have h1 : (spread - spread') / (2 * spread') =
              (1 / 2) * ((spread - spread') * (1 / spread')) := by ring
          rw [h1]
          linarith [mul_pos hsub_pos (one_div_pos.mpr hsp')]
      _ < (spread - spread') * R := mul_lt_mul_of_pos_left hR_lb (sub_pos.mpr hsp_lt)
  have htv : ‖t * v_q‖ < δ_q / 2 :=
    lt_of_lt_of_le (derivInner_tv_lt v_q ht) (min_le_left _ _)
  calc ‖q + t * v_q‖ ≤ ‖q‖ + ‖t * v_q‖ := norm_add_le _ _
    _ < spread' * R + δ_q := add_lt_add hqR (htv.trans (half_lt_self hδ_q))
    _ < spread' * R + (spread - spread') * R := by linarith [hδ_lt]
    _ = spread * R := by ring

def KernelPiece.derivInner {a : ℕ} {radius : ℝ} {inner inner' : Set ℂ}
    {room : Set (ComplexSpace a)} {spread spread' δ_in : ℝ}
    (hr : 0 < radius) (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in)
    (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (v_q : ℂ) (P : KernelPiece a radius inner room spread) :
    KernelPiece a radius inner' room spread' where
  fringe j R q ζ w :=
    fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (q, ζ, w) (v_q, 0, 0)
  formal jQ jq κ w :=
    if jq = 0 then 0 else -((jq - 1 : ℕ) : ℂ) * v_q * P.formal jQ (jq - 1) κ w
  infinite jQ α q ζ' w :=
    fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
      (q, ζ', w) (v_q, 0, 0)
  fringe_analytic j R :=
    ((ContinuousLinearMap.apply ℂ ℂ (v_q, (0 : Fin 5 → ℂ), (0 : ComplexSpace a))).comp_analyticOnNhd
      (P.fringe_analytic j R).fderiv).mono fun p hp => by
      have hR : 0 < R := pos_of_norm_lt_mul hsp' hp.2.1
      exact ⟨hin_ball p.1 hp.1 (Metric.mem_ball_self hδ_in),
        hp.2.1.trans (mul_lt_mul_of_pos_right hsp_lt hR), hp.2.2.1, hp.2.2.2⟩
  fringe_gevrey := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    have hqR_mem : ∀ q ∈ inner', ∀ R : ℝ, ‖q‖ < spread' * R →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖q + t * v_q‖ < spread * R :=
      fun _ hq _ hqR _ ht => derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR ht
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let K : ℝ := max 1 (1 / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have hfd := norm_fderiv_apply_le_of_ball
      (G := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (p := (q, ζ, w)) (v := (v_q, 0, 0)) hη
      (fun t ht => (P.fringe_analytic j R ((q, ζ, w) + t • (v_q, (0 : Fin 5 → ℂ), (0 : ComplexSpace a)))
        ⟨by simpa using (hq_mem q hq t ht).1, by simpa using hqR_mem q hq R hqR t ht,
          by simpa using hζ, by simpa using hw⟩).differentiableAt)
      (fun t ht => hb j R _ _ _ (by simpa using (hq_mem q hq t ht).1)
        (by simpa using hqR_mem q hq R hqR t ht) (by simpa using hζ) (by simpa using hw))
    calc ‖_‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) / η := hfd
      _ = (1 / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (1 / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ := by
    rcases jq with _ | m
    · simp only [ite_true]; exact analyticOnNhd_const
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      exact analyticOnNhd_const.mul (P.formal_analytic jQ m κ)
  formal_bound := by
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K : ℝ := max 1 (‖v_q‖ + 1)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * max 1 G, by positivity, fun jQ jq κ w hw => ?_⟩
    rcases jq with _ | m
    · simp only [ite_true, norm_zero]; positivity
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast]
      let G₁ : ℝ := max 1 G
      have hG₁1 : 1 ≤ G₁ := le_max_left _ _
      have hm_fac : (m : ℝ) * (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        have hnat : m * m.factorial ≤ (m + 1).factorial := by
          rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ (Nat.le_succ m)
        exact_mod_cast hnat
      have hpow_le : ‖v_q‖ * G ^ (jQ + m + 1) ≤ (K * G₁) ^ (jQ + (m + 1) + 1) := by
        have hvK : ‖v_q‖ ≤ K ^ (jQ + (m + 1) + 1) :=
          (by linarith [le_max_right 1 (‖v_q‖ + 1)] : ‖v_q‖ ≤ K).trans
            (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
        have hGG₁ : G ^ (jQ + m + 1) ≤ G₁ ^ (jQ + (m + 1) + 1) :=
          (pow_le_pow_left₀ hG.le (le_max_right 1 G) _).trans
            (pow_le_pow_right₀ hG₁1 (by omega))
        calc ‖v_q‖ * G ^ (jQ + m + 1)
            ≤ K ^ (jQ + (m + 1) + 1) * G₁ ^ (jQ + (m + 1) + 1) :=
              mul_le_mul hvK hGG₁ (by positivity) (by positivity)
          _ = (K * G₁) ^ (jQ + (m + 1) + 1) := (mul_pow _ _ _).symm
      calc (m : ℝ) * ‖v_q‖ * ‖P.formal jQ m κ w‖
          ≤ (m : ℝ) * ‖v_q‖ *
              (G ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ) /
                (2 * radius) ^ (∑ i, κ i)) :=
            mul_le_mul_of_nonneg_left (hb jQ m κ w hw) (by positivity)
        _ = (‖v_q‖ * G ^ (jQ + m + 1)) * (jQ.factorial : ℝ) * ((m : ℝ) * (m.factorial : ℝ)) /
              (2 * radius) ^ (∑ i, κ i) := by ring
        _ ≤ (K * G₁) ^ (jQ + (m + 1) + 1) * (jQ.factorial : ℝ) * ((m + 1).factorial : ℝ) /
              (2 * radius) ^ (∑ i, κ i) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul ?_ hm_fac (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
  inner_formal := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    have hqR_mem : ∀ q ∈ inner', ∀ R : ℝ, ‖q‖ < spread' * R →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖q + t * v_q‖ < spread * R :=
      fun _ hq _ hqR _ ht => derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR ht
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G_if, p₀, hG_if, hp₀, hif⟩ := P.inner_formal
    let G_max : ℝ := max 1 (max G_f G_if)
    have hG_max1 : 1 ≤ G_max := le_max_left _ _
    have hG_max_pos : 0 < G_max := by positivity
    let p₀' : ℝ := min ((5 / 6) * p₀) (1 / (2 * G_max))
    have hp₀' : 0 < p₀' := lt_min (by positivity) (by positivity)
    refine ⟨G_max, p₀', hG_max_pos, hp₀', fun p hp hp_le => ?_⟩
    have hp_56 : p ≤ (5 / 6) * p₀ := hp_le.trans (min_le_left _ _)
    have hp_G : p ≤ 1 / (2 * G_max) := hp_le.trans (min_le_right _ _)
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif ((4 / 5) * p) (by positivity) (by linarith)
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif ((6 / 5) * p) (by positivity) (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let d' : ℝ := min ((19 / 20) * min d₁ d₂) (Real.log 2 / 2 * p)
    have hd' : 0 < d' := lt_min (mul_pos (by norm_num) (lt_min hd₁ hd₂)) (by positivity)
    let C' : ℝ := max C₁ C₂ / η + 32 * (‖v_q‖ + 1)
    have hC' : 0 < C' := add_pos (div_pos (lt_max_of_lt_left hC₁) hη) (by positivity)
    refine ⟨d', C', hd', hC', fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
    let S : ℕ → ℂ := fun jq => chargeSeries (fun κ => P.formal jQ jq κ w) ζ
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R (q + t * v_q) ζ w -
      ∑ jq ∈ Finset.range J, S jq * (q + t * v_q)⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q + t * v_q, ζ, w) (v_q, 0, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q + t * v_q, ζ, w) :=
        (P.fringe_analytic jQ R (q + t * v_q, ζ, w)
          ⟨(hq_mem q hq t ht).1, hqR_mem q hq R hqR t ht, hζ, hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, ζ, w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t ζ) (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J, S jq * (q + u * v_q)⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => analyticAt_const.mul ?_
      exact ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).inv
        (hq_mem q hq t ht).2.2.2).pow jq
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t ht).differentiableAt).differentiableWithinAt
    have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ‖g t‖ ≤ max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
      intro t ht
      obtain ⟨hq_in, hlo, hhi, _⟩ := hq_mem q hq t ht
      have hqR_t := hqR_mem q hq R hqR t ht
      have hG_le : G_if ^ (jQ + 1) ≤ G_max ^ (jQ + 1) :=
        pow_le_pow_left₀ hG_if.le ((le_max_right G_f G_if).trans (le_max_right 1 _)) _
      rcases admissible_two_proportions hp hlo hhi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
      · have hb_t := hb₁ jQ R (q + t * v_q) ζ w hq_in hqR_t hζ hw J ha1 ha2
        have hexp : Real.exp (-(d₁ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₁ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_left d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₁ * ((19 / 20) * ‖q‖) ≤ d₁ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₁.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
      · have hb_t := hb₂ jQ R (q + t * v_q) ζ w hq_in hqR_t hζ hw J hb1_J hb2_J
        have hexp : Real.exp (-(d₂ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₂ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_right d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₂ * ((19 / 20) * ‖q‖) ≤ d₂ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₂.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have hq_ne : q ≠ 0 := by simpa using (hq_mem q hq 0 h0_2).2.2.2
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    have hg_deriv0 : deriv g 0 =
        fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) -
          ∑ jq ∈ Finset.range J, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => S jq * (q + u * v_q)⁻¹ ^ jq)
        (fun jq => S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) 0
        (fun jq _ => (hasDerivAt_inv_pow_slice hq_ne v_q jq).const_mul (S jq))
      exact (h1.sub h2).deriv
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
    let S' : ℕ → ℂ := fun jq' => chargeSeries
      (fun κ => if jq' = 0 then 0 else -((jq' - 1 : ℕ) : ℂ) * v_q * P.formal jQ (jq' - 1) κ w) ζ
    have hS'0 : S' 0 = 0 := by simp [S', chargeSeries]
    have hS'_succ : ∀ jq : ℕ, S' (jq + 1) = -(jq : ℂ) * v_q * S jq := by
      intro jq
      dsimp [S', S]
      rw [← chargeSeries_const_mul]
    change ‖fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) - ∑ jq' ∈ Finset.range J, S' jq' * q⁻¹ ^ jq'‖ ≤ _
    rcases J with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hg_deriv0 ⊢
      rw [← hg_deriv0]
      calc ‖deriv g 0‖
          ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖))) / η := hcauchy
        _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖)) := by ring
        _ ≤ C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _))
              (Real.exp_nonneg _)
            dsimp [C']; linarith [norm_nonneg v_q]
    · have hsum_S' : (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          ∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
        rw [Finset.sum_range_succ', hS'0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun jq _ => ?_
        rw [hS'_succ]; ring
      have hsum_split : (∑ jq ∈ Finset.range (m + 1), S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) =
          (∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) +
            S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := Finset.sum_range_succ _ m
      have htarget : fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) -
            (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          deriv g 0 + S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := by
        rw [hg_deriv0, hsum_S', hsum_split]; ring
      have hSm_bound : ‖S m‖ ≤ 32 * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) := by
        have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
        rw [← h32]
        refine norm_chargeSeries_of_half_ball hr (by positivity) hζ fun κ => ?_
        have hGf_le : G_f ^ (jQ + m + 1) ≤ G_max ^ (jQ + m + 1) :=
          pow_le_pow_left₀ hG_f.le ((le_max_left G_f G_if).trans (le_max_right 1 _)) _
        refine (hfb jQ m κ w hw).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGf_le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hbnd_exp := gevrey_boundary_exp_bound m hq_pos hG_max1 hp hp_G hJ1 hJ2
      have hexp_d' : Real.exp (-((Real.log 2 / 2 * p) * ‖q‖)) ≤ Real.exp (-(d' * ‖q‖)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le))
      have hbterm : ‖S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1))‖ ≤
          (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_inv]
        have hv_le : ‖v_q‖ ≤ ‖v_q‖ + 1 := by linarith
        calc ‖S m‖ * ((m : ℝ) * ‖v_q‖ * ‖q‖⁻¹ ^ (m + 1))
            ≤ (32 * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ))) *
                ((m : ℝ) * (‖v_q‖ + 1) * ‖q‖⁻¹ ^ (m + 1)) := by
              refine mul_le_mul hSm_bound ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg m)) (by positivity)
          _ = (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                (G_max ^ m * (m : ℝ) * (m.factorial : ℝ) * ‖q‖⁻¹ ^ (m + 1)) := by
              have hpow_add : G_max ^ (jQ + m + 1) = G_max ^ (jQ + 1) * G_max ^ m := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_add]; ring
          _ ≤ (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) :=
              mul_le_mul_of_nonneg_left (hbnd_exp.trans hexp_d') (by positivity)
      rw [htarget]
      calc ‖deriv g 0 + _‖ ≤ ‖deriv g 0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) +
              (32 * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) := by
            refine add_le_add ?_ hbterm
            calc ‖deriv g 0‖
                ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖))) / η := hcauchy
              _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖)) := by ring
        _ = C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            dsimp [C']; ring
  infinite_analytic jQ α :=
    ((ContinuousLinearMap.apply ℂ ℂ (v_q, (0 : Fin 3 → ℂ), (0 : ComplexSpace a))).comp_analyticOnNhd
      (P.infinite_analytic jQ α).fderiv).mono
      (Set.prod_mono (fun q hq => hin_ball q hq (Metric.mem_ball_self hδ_in))
        (Set.prod_mono Subset.rfl Subset.rfl))
  infinite_anchor := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    have hqR_mem : ∀ q ∈ inner', ∀ R : ℝ, ‖q‖ < spread' * R →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), ‖q + t * v_q‖ < spread * R :=
      fun _ hq _ hqR _ ht => derivInner_R_mem hsp' hsp_lt hδ_in hin_gt v_q hq hqR ht
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨C / η, div_pos hC hη, fun jQ R q ζ w hq hqR hζ hw => ?_⟩
    have hζ_r : ζ ∈ Metric.ball 0 radius :=
      Metric.ball_subset_ball (half_le_self hr.le) hζ
    have htail_r : chargeTail ζ ∈ Metric.ball 0 radius := by
      rw [Metric.mem_ball, dist_zero_right] at hζ_r ⊢
      refine (pi_norm_lt_iff hr).mpr fun m => ?_
      fin_cases m <;> exact (norm_le_pi_norm ζ _).trans_lt hζ_r
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let G_inf : (Fin 2 → ℕ) → ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun α pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R (q + t * v_q) ζ w -
      chargeProfileSum N (P.infinite jQ) (q + t * v_q) ζ w
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q + t * v_q, ζ, w) (v_q, 0, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q + t * v_q, ζ, w) :=
        (P.fringe_analytic jQ R (q + t * v_q, ζ, w)
          ⟨(hq_mem q hq t ht).1, hqR_mem q hq R hqR t ht, hζ_r, hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, ζ, w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t ζ) (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hinf_hd : ∀ α : Fin 2 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.infinite jQ α (q + u * v_q) (chargeTail ζ) w)
          (fderiv ℂ (G_inf α) (q + t * v_q, chargeTail ζ, w) (v_q, 0, 0)) t := by
      intro α t ht
      have hd_inf : DifferentiableAt ℂ (G_inf α) (q + t * v_q, chargeTail ζ, w) :=
        (P.infinite_analytic jQ α (q + t * v_q, chargeTail ζ, w)
          ⟨(hq_mem q hq t ht).1, htail_r, hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, chargeTail ζ, w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t (chargeTail ζ)) (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
    have hprof_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) (q + u * v_q) ζ w)
          (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q + t * v_q, chargeTail ζ, w) (v_q, 0, 0) *
              ζ 0 ^ a₀ * ζ 1 ^ a₁) t := by
      intro t ht
      unfold chargeProfileSum
      refine hasDerivAt_finset_sum _ _ _ t fun a₀ _ => ?_
      refine hasDerivAt_finset_sum _ _ _ t fun a₁ _ => ?_
      exact ((hinf_hd ![a₀, a₁] t ht).mul_const (ζ 0 ^ a₀)).mul_const (ζ 1 ^ a₁)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
      fun t ht => ((hfr_hd t ht).sub (hprof_hd t ht)).differentiableAt.differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have hg_deriv0 : deriv g 0 =
        fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0) -
          chargeProfileSum N (fun α q' ζ' w' =>
            fderiv ℂ (G_inf α) (q', ζ', w') (v_q, 0, 0)) q ζ w := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R (q + u * v_q) ζ w)
          (fderiv ℂ G_fr (q, ζ, w) (v_q, 0, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 : HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) (q + u * v_q) ζ w)
          (chargeProfileSum N (fun α q' ζ' w' =>
            fderiv ℂ (G_inf α) (q', ζ', w') (v_q, 0, 0)) q ζ w) 0 := by
        simpa [chargeProfileSum] using hprof_hd 0 h0_2
      exact (h1.sub h2).deriv
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ R (q + t * v_q) ζ w (hq_mem q hq t ht).1 (hqR_mem q hq R hqR t ht) hζ hw)
      (Metric.mem_ball_self hη)
    rw [hg_deriv0] at hcauchy
    calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
          (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) / η := hcauchy
      _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
          (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring
  infinite_formal α := by
    let η : ℝ := derivInnerEta spread spread' δ_in v_q
    have hη : 0 < η := derivInnerEta_pos hsp' hsp_lt hδ_in v_q
    have hq_mem : ∀ q ∈ inner', ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        q + t * v_q ∈ inner ∧ (19 / 20) * ‖q‖ ≤ ‖q + t * v_q‖ ∧
        ‖q + t * v_q‖ ≤ (21 / 20) * ‖q‖ ∧ q + t * v_q ≠ 0 :=
      fun _ hq _ ht => derivInner_mem hsp' hsp_lt hδ_in hin_ball hin_gt v_q hq ht
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G_if, p₀, hG_if, hp₀, hif⟩ := P.infinite_formal α
    let G_max : ℝ := max 1 (max G_f G_if)
    have hG_max1 : 1 ≤ G_max := le_max_left _ _
    have hG_max_pos : 0 < G_max := by positivity
    let p₀' : ℝ := min ((5 / 6) * p₀) (1 / (2 * G_max))
    have hp₀' : 0 < p₀' := lt_min (by positivity) (by positivity)
    refine ⟨G_max, p₀', hG_max_pos, hp₀', fun p hp hp_le => ?_⟩
    have hp_56 : p ≤ (5 / 6) * p₀ := hp_le.trans (min_le_left _ _)
    have hp_G : p ≤ 1 / (2 * G_max) := hp_le.trans (min_le_right _ _)
    obtain ⟨d₁, C₁, hd₁, hC₁, hb₁⟩ := hif ((4 / 5) * p) (by positivity) (by linarith)
    obtain ⟨d₂, C₂, hd₂, hC₂, hb₂⟩ := hif ((6 / 5) * p) (by positivity) (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let d' : ℝ := min ((19 / 20) * min d₁ d₂) (Real.log 2 / 2 * p)
    have hd' : 0 < d' := lt_min (mul_pos (by norm_num) (lt_min hd₁ hd₂)) (by positivity)
    let K_α : ℝ := 8 / (2 * radius) ^ (α 0 + α 1)
    have hK_α : 0 < K_α := by dsimp [K_α]; positivity
    let C' : ℝ := max C₁ C₂ / η + K_α * (‖v_q‖ + 1)
    have hC' : 0 < C' := add_pos (div_pos (lt_max_of_lt_left hC₁) hη) (by positivity)
    refine ⟨d', C', hd', hC', fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    let S : ℕ → ℂ := fun jq =>
      chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ'
    let G_inf : ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.infinite jQ α (q + t * v_q) ζ' w -
      ∑ jq ∈ Finset.range J, S jq * (q + t * v_q)⁻¹ ^ jq
    have hinf_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.infinite jQ α (q + u * v_q) ζ' w)
          (fderiv ℂ G_inf (q + t * v_q, ζ', w) (v_q, 0, 0)) t := by
      intro t ht
      have hd_inf : DifferentiableAt ℂ G_inf (q + t * v_q, ζ', w) :=
        (P.infinite_analytic jQ α (q + t * v_q, ζ', w)
          ⟨(hq_mem q hq t ht).1, hζ', hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, ζ', w)) (v_q, 0, 0) t :=
        hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
          (hasDerivAt_prodMk (hasDerivAt_const t ζ') (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J, S jq * (q + u * v_q)⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => analyticAt_const.mul ?_
      exact ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).inv
        (hq_mem q hq t ht).2.2.2).pow jq
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hinf_hd t ht).differentiableAt.sub
        (hsum_an t ht).differentiableAt).differentiableWithinAt
    have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ‖g t‖ ≤ max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
      intro t ht
      obtain ⟨hq_in, hlo, hhi, _⟩ := hq_mem q hq t ht
      have hG_le : G_if ^ (jQ + 1) ≤ G_max ^ (jQ + 1) :=
        pow_le_pow_left₀ hG_if.le ((le_max_right G_f G_if).trans (le_max_right 1 _)) _
      rcases admissible_two_proportions hp hlo hhi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
      · have hb_t := hb₁ jQ (q + t * v_q) ζ' w hq_in hζ' hw J ha1 ha2
        have hexp : Real.exp (-(d₁ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₁ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_left d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₁ * ((19 / 20) * ‖q‖) ≤ d₁ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₁.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
      · have hb_t := hb₂ jQ (q + t * v_q) ζ' w hq_in hζ' hw J hb1_J hb2_J
        have hexp : Real.exp (-(d₂ * ‖q + t * v_q‖)) ≤ Real.exp (-(d' * ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have h1 : d' * ‖q‖ ≤ (19 / 20) * min d₁ d₂ * ‖q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q)
          have h2 : (19 / 20) * min d₁ d₂ * ‖q‖ ≤ d₂ * ((19 / 20) * ‖q‖) := by
            have := mul_le_mul_of_nonneg_right (min_le_right d₁ d₂) (norm_nonneg q)
            linarith
          have h3 : d₂ * ((19 / 20) * ‖q‖) ≤ d₂ * ‖q + t * v_q‖ :=
            mul_le_mul_of_nonneg_left hlo hd₂.le
          linarith
        refine hb_t.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right C₁ C₂) hG_le (by positivity) (by positivity))
          (Nat.cast_nonneg _)
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have hq_ne : q ≠ 0 := by simpa using (hq_mem q hq 0 h0_2).2.2.2
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    have hg_deriv0 : deriv g 0 =
        fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0) -
          ∑ jq ∈ Finset.range J, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
      have h1 : HasDerivAt (fun u : ℂ => P.infinite jQ α (q + u * v_q) ζ' w)
          (fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0)) 0 := by
        simpa using hinf_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => S jq * (q + u * v_q)⁻¹ ^ jq)
        (fun jq => S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) 0
        (fun jq _ => (hasDerivAt_inv_pow_slice hq_ne v_q jq).const_mul (S jq))
      exact (h1.sub h2).deriv
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
    let S' : ℕ → ℂ := fun jq' => chargeSeries
      (fun κ' => if jq' = 0 then 0
        else -((jq' - 1 : ℕ) : ℂ) * v_q *
          P.formal jQ (jq' - 1) ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ'
    have hS'0 : S' 0 = 0 := by simp [S', chargeSeries]
    have hS'_succ : ∀ jq : ℕ, S' (jq + 1) = -(jq : ℂ) * v_q * S jq := by
      intro jq
      dsimp [S', S]
      rw [← chargeSeries_const_mul]
    change ‖fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0) - ∑ jq' ∈ Finset.range J, S' jq' * q⁻¹ ^ jq'‖ ≤ _
    rcases J with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hg_deriv0 ⊢
      rw [← hg_deriv0]
      calc ‖deriv g 0‖
          ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖))) / η := hcauchy
        _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
              Real.exp (-(d' * ‖q‖)) := by ring
        _ ≤ C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _))
              (Real.exp_nonneg _)
            dsimp [C']; linarith [mul_pos hK_α (by positivity : 0 < ‖v_q‖ + 1)]
    · have hsum_S' : (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          ∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1)) := by
        rw [Finset.sum_range_succ', hS'0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun jq _ => ?_
        rw [hS'_succ]; ring
      have hsum_split : (∑ jq ∈ Finset.range (m + 1), S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) =
          (∑ jq ∈ Finset.range m, S jq * (-(jq : ℂ) * v_q * q⁻¹ ^ (jq + 1))) +
            S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := Finset.sum_range_succ _ m
      have htarget : fderiv ℂ G_inf (q, ζ', w) (v_q, 0, 0) -
            (∑ jq' ∈ Finset.range (m + 1), S' jq' * q⁻¹ ^ jq') =
          deriv g 0 + S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1)) := by
        rw [hg_deriv0, hsum_S', hsum_split]; ring
      have hSm_bound : ‖S m‖ ≤ K_α * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) := by
        have h8 : (2 : ℝ) ^ 3 * ((G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) /
            (2 * radius) ^ (α 0 + α 1)) =
          K_α * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ)) := by
          dsimp [K_α]; norm_num; ring
        rw [← h8]
        refine norm_chargeSeries_of_half_ball hr (by positivity) hζ' fun κ' => ?_
        have hGf_le : G_f ^ (jQ + m + 1) ≤ G_max ^ (jQ + m + 1) :=
          pow_le_pow_left₀ hG_f.le ((le_max_left G_f G_if).trans (le_max_right 1 _)) _
        have hb_κ := hfb jQ m ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
        rw [sum_embedTail, pow_add (2 * radius), ← div_div] at hb_κ
        refine hb_κ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGf_le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      have hbnd_exp := gevrey_boundary_exp_bound m hq_pos hG_max1 hp hp_G hJ1 hJ2
      have hexp_d' : Real.exp (-((Real.log 2 / 2 * p) * ‖q‖)) ≤ Real.exp (-(d' * ‖q‖)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le))
      have hbterm : ‖S m * (-(m : ℂ) * v_q * q⁻¹ ^ (m + 1))‖ ≤
          (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_inv]
        have hv_le : ‖v_q‖ ≤ ‖v_q‖ + 1 := by linarith
        calc ‖S m‖ * ((m : ℝ) * ‖v_q‖ * ‖q‖⁻¹ ^ (m + 1))
            ≤ (K_α * (G_max ^ (jQ + m + 1) * (jQ.factorial : ℝ) * (m.factorial : ℝ))) *
                ((m : ℝ) * (‖v_q‖ + 1) * ‖q‖⁻¹ ^ (m + 1)) := by
              refine mul_le_mul hSm_bound ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg m)) (by positivity)
          _ = (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                (G_max ^ m * (m : ℝ) * (m.factorial : ℝ) * ‖q‖⁻¹ ^ (m + 1)) := by
              have hpow_add : G_max ^ (jQ + m + 1) = G_max ^ (jQ + 1) * G_max ^ m := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_add]; ring
          _ ≤ (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) :=
              mul_le_mul_of_nonneg_left (hbnd_exp.trans hexp_d') (by positivity)
      rw [htarget]
      calc ‖deriv g 0 + _‖ ≤ ‖deriv g 0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) +
              (K_α * (‖v_q‖ + 1)) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                Real.exp (-(d' * ‖q‖)) := by
            refine add_le_add ?_ hbterm
            calc ‖deriv g 0‖
                ≤ (max C₁ C₂ * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖))) / η := hcauchy
              _ = (max C₁ C₂ / η) * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) *
                    Real.exp (-(d' * ‖q‖)) := by ring
        _ = C' * G_max ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d' * ‖q‖)) := by
            dsimp [C']; ring

lemma sum_update_succ_eq {r : ℕ} (κ : Fin r → ℕ) (i : Fin r) :
    (∑ l : Fin r, Function.update κ i (κ i + 1) l) = (∑ l : Fin r, κ l) + 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun l => Function.update κ i (κ i + 1) l)
    (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun l => κ l) (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hrest : (∑ l ∈ Finset.univ.erase i, Function.update κ i (κ i + 1) l) =
      ∑ l ∈ Finset.univ.erase i, κ l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest]
  omega

lemma nat_succ_div_two_radius_pow_le {radius' radius : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) {k s : ℕ} (hk : k ≤ s + 1) :
    (k : ℝ) / (2 * radius) ^ s ≤ (1 / (1 - radius' / radius)) / (2 * radius') ^ s := by
  have hr : 0 < radius := hr'.trans hr_lt
  let t : ℝ := radius' / radius
  have ht0 : 0 ≤ t := div_nonneg hr'.le hr.le
  have ht1 : t < 1 := (div_lt_one hr).mpr hr_lt
  have hpow : (2 * radius') ^ s / (2 * radius) ^ s = t ^ s := by
    rw [← div_pow]
    congr 1
    dsimp [t]
    field_simp [hr.ne']
  have hk_le : (k : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  have hmul : (k : ℝ) * t ^ s ≤ 1 / (1 - t) :=
    (mul_le_mul_of_nonneg_right hk_le (pow_nonneg ht0 s)).trans (nat_succ_mul_pow_le ht0 ht1 s)
  rw [div_le_div_iff₀ (by positivity : 0 < (2 * radius) ^ s)
    (by positivity : 0 < (2 * radius') ^ s)]
  have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (2 * radius) ^ s)
  have hlhs : (k : ℝ) * (2 * radius') ^ s = (k : ℝ) * t ^ s * (2 * radius) ^ s := by
    rw [← hpow]
    field_simp [(by positivity : 0 < (2 * radius) ^ s).ne']
  rwa [hlhs]

lemma chargeSeries_linear_deriv_coord {r : ℕ} {c : (Fin r → ℕ) → ℂ}
    {ζ : Fin r → ℂ} (i : Fin r) (c₀ c₁ : ℂ) {C radius' radius : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hC : 0 ≤ C)
    (hζ : ζ ∈ Metric.ball 0 radius')
    (hc : ∀ κ, ‖c κ‖ ≤ C / (2 * radius) ^ (∑ l, κ l)) :
    let η : ℝ := (radius - radius') / 8
    AnalyticOnNhd ℂ (fun t : ℂ => chargeSeries c (Function.update ζ i (ζ i + t)))
        (Metric.ball 0 (4 * η)) ∧
      (c₀ + c₁ * ζ i) *
          deriv (fun t : ℂ => chargeSeries c (Function.update ζ i (ζ i + t))) 0 =
        chargeSeries (fun κ =>
          c₀ * ((κ i + 1 : ℕ) : ℂ) * c (Function.update κ i (κ i + 1)) +
            c₁ * ((κ i : ℕ) : ℂ) * c κ) ζ := by
  intro η
  have hr : 0 < radius := hr'.trans hr_lt
  have hη : 0 < η := by dsimp [η]; linarith
  have hmargin : radius' + 4 * η < 2 * radius := by dsimp [η]; linarith
  obtain ⟨han, hder⟩ := chargeSeries_slice_zeta i hη hC (by positivity : 0 < 2 * radius)
    hζ hmargin hc
  refine ⟨han, ?_⟩
  rw [hder]
  let dc : (Fin r → ℕ) → ℂ := fun κ => ((κ i + 1 : ℕ) : ℂ) * c (Function.update κ i (κ i + 1))
  have h1 : c₀ * chargeSeries dc ζ = chargeSeries (fun κ => c₀ * dc κ) ζ :=
    chargeSeries_const_mul c₀ dc ζ
  have h2 : (c₁ * ζ i) * chargeSeries dc ζ =
      chargeSeries (fun κ => c₁ * ((κ i : ℕ) : ℂ) * c κ) ζ := by
    rw [mul_assoc, chargeSeries_mul_coord, chargeSeries_const_mul]
    unfold chargeSeries
    refine tsum_congr fun κ => ?_
    congr 1
    rcases Nat.eq_zero_or_pos (κ i) with h0 | hpos
    · simp [h0]
    · have hne : κ i ≠ 0 := hpos.ne'
      simp only [hne, ite_false, dc, Function.update_self, Function.update_idem]
      have hsub : κ i - 1 + 1 = κ i := Nat.sub_add_cancel hpos
      have hupd : Function.update κ i (κ i - 1 + 1) = κ := by
        rw [hsub, Function.update_eq_self]
      rw [hupd, hsub, mul_assoc]
  let K_rad : ℝ := 1 / (1 - radius' / radius)
  have hK_rad : 0 ≤ K_rad := div_nonneg zero_le_one (sub_nonneg.mpr ((div_lt_one hr).mpr hr_lt).le)
  have hsum1 : Summable (fun κ => (c₀ * dc κ) * chargeMonomial ζ κ) := by
    refine chargeSeries_summable
      (C := ‖c₀‖ * C / (2 * radius) * K_rad) (R := 2 * radius') (ρ := radius')
      (by positivity) (by positivity) (by linarith) hζ fun κ => ?_
    dsimp only [dc]
    rw [← mul_assoc, norm_mul, norm_mul, Complex.norm_natCast]
    have hbu := hc (Function.update κ i (κ i + 1))
    rw [sum_update_succ_eq, pow_succ' (2 * radius)] at hbu
    have hk_le : κ i + 1 ≤ (∑ l, κ l) + 1 :=
      Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) 1
    have hrad := nat_succ_div_two_radius_pow_le hr' hr_lt hk_le
    calc ‖c₀‖ * ((κ i + 1 : ℕ) : ℝ) * ‖c (Function.update κ i (κ i + 1))‖
        ≤ ‖c₀‖ * ((κ i + 1 : ℕ) : ℝ) * (C / ((2 * radius) * (2 * radius) ^ (∑ l, κ l))) :=
          mul_le_mul_of_nonneg_left hbu (by positivity)
      _ = (‖c₀‖ * C / (2 * radius)) * (((κ i + 1 : ℕ) : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
      _ ≤ (‖c₀‖ * C / (2 * radius)) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = (‖c₀‖ * C / (2 * radius) * K_rad) / (2 * radius') ^ (∑ l, κ l) := by ring
  have hsum2 : Summable (fun κ => (c₁ * ((κ i : ℕ) : ℂ) * c κ) * chargeMonomial ζ κ) := by
    refine chargeSeries_summable
      (C := ‖c₁‖ * C * K_rad) (R := 2 * radius') (ρ := radius')
      (by positivity) (by positivity) (by linarith) hζ fun κ => ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hk_le : κ i ≤ (∑ l, κ l) + 1 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)
    have hrad := nat_succ_div_two_radius_pow_le hr' hr_lt hk_le
    calc ‖c₁‖ * (κ i : ℝ) * ‖c κ‖
        ≤ ‖c₁‖ * (κ i : ℝ) * (C / (2 * radius) ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_left (hc κ) (by positivity)
      _ = (‖c₁‖ * C) * ((κ i : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
      _ ≤ (‖c₁‖ * C) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = (‖c₁‖ * C * K_rad) / (2 * radius') ^ (∑ l, κ l) := by ring
  rw [add_mul, h1, h2, ← chargeSeries_add hsum1 hsum2]
  unfold chargeSeries
  refine tsum_congr fun κ => ?_
  dsimp only [dc]
  ring

lemma analyticOnNhd_snd_fst_coord {a r : ℕ} (j : Fin r)
    (S : Set (ℂ × (Fin r → ℂ) × ComplexSpace a)) :
    AnalyticOnNhd ℂ (fun p : ℂ × (Fin r → ℂ) × ComplexSpace a => p.2.1 j) S := by
  let L : (ℂ × (Fin r → ℂ) × ComplexSpace a) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.fst ℂ (Fin r → ℂ) (ComplexSpace a)).comp
        (ContinuousLinearMap.snd ℂ ℂ ((Fin r → ℂ) × ComplexSpace a)))
  exact fun p _ => L.analyticAt p

lemma zeta_shift_mem_ball {r : ℕ} {radius' radius : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    {ζ : Fin r → ℂ} (j : Fin r) (hζ : ζ ∈ Metric.ball 0 radius')
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (4 * ((radius - radius') / 8))) :
    ζ + t • Pi.single j (1 : ℂ) ∈ Metric.ball 0 radius := by
  have hr : 0 < radius := hr'.trans hr_lt
  rw [Metric.mem_ball, dist_zero_right] at hζ ht ⊢
  refine (pi_norm_lt_iff hr).mpr fun l => ?_
  rw [pi_add_smul_single_eq_update]
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]
    calc ‖ζ j + t‖ ≤ ‖ζ j‖ + ‖t‖ := norm_add_le _ _
      _ < radius' + 4 * ((radius - radius') / 8) :=
          add_lt_add_of_le_of_lt ((norm_le_pi_norm ζ j).trans hζ.le) ht
      _ < radius := by linarith
  · simp only [Function.update_of_ne hlj]
    exact ((norm_le_pi_norm ζ l).trans_lt hζ).trans hr_lt

abbrev tailIdx (m : Fin 3) : Fin 5 := ⟨m.val + 2, by omega⟩

abbrev headIdx (b : Fin 2) : Fin 5 := ⟨b.val, by omega⟩

lemma analyticOnNhd_fderiv_fringe_zeta {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hr_lt : radius' < radius)
    (P : KernelPiece a radius inner room spread) (idx : Fin 5) (j : ℕ) (R : ℝ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        fderiv ℂ (fun qζw : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R qζw.1 qζw.2.1 qζw.2.2)
          p (0, Pi.single idx 1, 0))
      {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room} := by
  let L : ((ℂ × (Fin 5 → ℂ) × ComplexSpace a) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Pi.single idx (1 : ℂ), (0 : ComplexSpace a))
  have hbase : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        fderiv ℂ (fun qζw : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R qζw.1 qζw.2.1 qζw.2.2)
          p (0, Pi.single idx 1, 0))
      {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room} :=
    L.comp_analyticOnNhd (P.fringe_analytic j R).fderiv
  exact hbase.mono fun _ hp => ⟨hp.1, hp.2.1, Metric.ball_subset_ball hr_lt.le hp.2.2.1, hp.2.2.2⟩

lemma norm_fderiv_fringe_zeta_le {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (P : KernelPiece a radius inner room spread) (idx : Fin 5)
    {B : ℝ} (j : ℕ) (R : ℝ) {q : ℂ} {ζ : Fin 5 → ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner) (hqR : ‖q‖ < spread * R) (hζ : ζ ∈ Metric.ball 0 radius') (hw : w ∈ room)
    (hb : ∀ ζ' ∈ Metric.ball (0 : Fin 5 → ℂ) radius, ‖P.fringe j R q ζ' w‖ ≤ B) :
    ‖fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (q, ζ, w) (0, Pi.single idx 1, 0)‖ ≤ B / ((radius - radius') / 8) := by
  let η : ℝ := (radius - radius') / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun pt => P.fringe j R pt.1 pt.2.1 pt.2.2
  let g : ℂ → ℂ := fun t => P.fringe j R q (ζ + t • Pi.single idx 1) w
  have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt g (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
    intro t ht
    have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
      (P.fringe_analytic j R (q, ζ + t • Pi.single idx 1, w)
        ⟨hq, hqR, zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht), hw⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
        (0, Pi.single idx 1, 0) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk
          (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
          (hasDerivAt_const t w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
    fun t ht => (hfr_hd t ht).differentiableAt.differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hg0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) := by
    have hd0 : HasDerivAt g (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
      simpa using hfr_hd 0 h0_2
    exact hd0.deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb (ζ + t • Pi.single idx 1) (zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht)))
    (Metric.mem_ball_self hη)
  rwa [hg0] at hcauchy

def KernelPiece.derivTailLinear {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (m : Fin 3) (c₀ c₁ : ℂ) (P : KernelPiece a radius inner room spread) :
    KernelPiece a radius' inner room spread where
  fringe j R q ζ w :=
    (c₀ + c₁ * ζ (tailIdx m)) *
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, Pi.single (tailIdx m) 1, 0)
  formal jQ jq κ w :=
    c₀ * ((κ (tailIdx m) + 1 : ℕ) : ℂ) *
        P.formal jQ jq (Function.update κ (tailIdx m) (κ (tailIdx m) + 1)) w +
      c₁ * ((κ (tailIdx m) : ℕ) : ℂ) * P.formal jQ jq κ w
  infinite jQ α q ζ' w :=
    (c₀ + c₁ * ζ' m) *
      fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
        (q, ζ', w) (0, Pi.single m 1, 0)
  fringe_analytic j R := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => c₀ + c₁ * p.2.1 (tailIdx m))
        {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room} :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord (tailIdx m) _))
    exact hlin_an.mul (analyticOnNhd_fderiv_fringe_zeta hr_lt P (tailIdx m) j R)
  fringe_gevrey := by
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    let K : ℝ := max 1 (M_c / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c₀ + c₁ * ζ idx‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ idx).trans hζ_lt.le)
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hfd := norm_fderiv_fringe_zeta_le hr' hr_lt P idx j R hq hqR hζ hw
      (fun ζ' hζ' => hb j R q ζ' w hq hqR hζ' hw)
    rw [norm_mul]
    calc ‖c₀ + c₁ * ζ idx‖ * ‖_‖
        ≤ M_c * (G ^ (j + 1) * (j.factorial : ℝ) / η) :=
          mul_le_mul hmc hfd (norm_nonneg _) (by positivity)
      _ = (M_c / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (M_c / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ :=
    (analyticOnNhd_const.mul (P.formal_analytic jQ jq _)).add
      (analyticOnNhd_const.mul (P.formal_analytic jQ jq κ))
  formal_bound := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := tailIdx m
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K_rad : ℝ := 1 / (1 - radius' / radius)
    have hK_rad_pos : 0 < K_rad :=
      div_pos one_pos (sub_pos.mpr ((div_lt_one hr).mpr hr_lt))
    let M_f : ℝ := (‖c₀‖ / (2 * radius) + ‖c₁‖ + 1) * K_rad
    let K : ℝ := max 1 M_f
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    let E : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)
    have hE_nn : 0 ≤ E := by dsimp [E]; positivity
    have hb1 := hb jQ jq (Function.update κ idx (κ idx + 1)) w hw
    rw [sum_update_succ_eq, pow_succ' (2 * radius)] at hb1
    have hk1_le : κ idx + 1 ≤ (∑ l, κ l) + 1 :=
      Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)) 1
    have hk2_le : κ idx ≤ (∑ l, κ l) + 1 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)).trans (Nat.le_succ _)
    have hrad1 := nat_succ_div_two_radius_pow_le hr' hr_lt hk1_le
    have hrad2 := nat_succ_div_two_radius_pow_le hr' hr_lt hk2_le
    have ht1 : ‖c₀ * ((κ idx + 1 : ℕ) : ℂ) *
          P.formal jQ jq (Function.update κ idx (κ idx + 1)) w‖ ≤
        (‖c₀‖ / (2 * radius) * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖c₀‖ * ((κ idx + 1 : ℕ) : ℝ) * ‖P.formal jQ jq (Function.update κ idx (κ idx + 1)) w‖
          ≤ ‖c₀‖ * ((κ idx + 1 : ℕ) : ℝ) * (E / ((2 * radius) * (2 * radius) ^ (∑ l, κ l))) :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ = (‖c₀‖ / (2 * radius) * E) * (((κ idx + 1 : ℕ) : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by
            ring
        _ ≤ (‖c₀‖ / (2 * radius) * E) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left hrad1 (by positivity)
        _ = (‖c₀‖ / (2 * radius) * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by ring
    have ht2 : ‖c₁ * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w‖ ≤
        (‖c₁‖ * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖c₁‖ * (κ idx : ℝ) * ‖P.formal jQ jq κ w‖
          ≤ ‖c₁‖ * (κ idx : ℝ) * (E / (2 * radius) ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left (hb jQ jq κ w hw) (by positivity)
        _ = (‖c₁‖ * E) * ((κ idx : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
        _ ≤ (‖c₁‖ * E) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left hrad2 (by positivity)
        _ = (‖c₁‖ * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ M_f * (E / (2 * radius') ^ (∑ l, κ l)) := by
          have hadd := add_le_add ht1 ht2
          have hM : (‖c₀‖ / (2 * radius) * K_rad + ‖c₁‖ * K_rad) ≤ M_f := by
            dsimp [M_f]; nlinarith [hK_rad_pos]
          exact hadd.trans (by
            have : ‖c₀‖ / (2 * radius) * K_rad * (E / (2 * radius') ^ (∑ l, κ l)) +
                ‖c₁‖ * K_rad * (E / (2 * radius') ^ (∑ l, κ l)) =
              (‖c₀‖ / (2 * radius) * K_rad + ‖c₁‖ * K_rad) *
                (E / (2 * radius') ^ (∑ l, κ l)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hM (by positivity))
      _ ≤ K ^ (jQ + jq + 1) * (E / (2 * radius') ^ (∑ l, κ l)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 M_f).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
      _ = (K * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius') ^ (∑ l, κ l) := by dsimp [E]; rw [mul_pow]; ring
  inner_formal := by
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_c * C / η, hd, by dsimp [M_c]; positivity,
      fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c₀ + c₁ * ζ idx‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ idx).trans hζ_lt.le)
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) (Metric.ball 0 (4 * η)) ∧
        (c₀ + c₁ * ζ idx) *
          deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) 0 =
          chargeSeries (fun κ =>
            c₀ * ((κ idx + 1 : ℕ) : ℂ) * P.formal jQ jq (Function.update κ idx (κ idx + 1)) w +
              c₁ * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ := fun jq =>
      chargeSeries_linear_deriv_coord idx c₀ c₁ hr' hr_lt
        (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
        hζ (fun κ => hfb jQ jq κ w hw)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + t • Pi.single idx 1) * q⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
          ⟨hq, hqR, zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht), hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
          (0, Pi.single idx 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + u • Pi.single idx 1) * q⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => ?_
      simp_rw [pi_add_smul_single_eq_update]
      exact ((hser jq).1 t ht).mul analyticAt_const
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c₀ + c₁ * ζ idx) * deriv g 0 =
        (c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ =>
              c₀ * ((κ idx + 1 : ℕ) : ℂ) *
                  P.formal jQ jq (Function.update κ idx (κ idx + 1)) w +
                c₁ * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ * q⁻¹ ^ jq := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (ζ + u • Pi.single idx 1) * q⁻¹ ^ jq)
        (fun jq => deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (Function.update ζ idx (ζ idx + u))) 0 * q⁻¹ ^ jq) 0
        (fun jq _ => by
          simp_rw [pi_add_smul_single_eq_update]
          exact (((hser jq).1 0 h0_4).differentiableAt.hasDerivAt).mul_const (q⁻¹ ^ jq))
      have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J, deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + u))) 0 * q⁻¹ ^ jq := (h1.sub h2).deriv
      rw [hd0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [← mul_assoc, (hser jq).2]
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR
        (zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht)) hw J hJ1 hJ2)
      (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖(c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    calc ‖c₀ + c₁ * ζ idx‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
  infinite_analytic jQ α := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => c₀ + c₁ * p.2.1 m)
        (inner ×ˢ Metric.ball 0 radius' ×ˢ room) :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord m _))
    have hfd_an :=
      ((ContinuousLinearMap.apply ℂ ℂ
        ((0 : ℂ), Pi.single m (1 : ℂ), (0 : ComplexSpace a))).comp_analyticOnNhd
        (P.infinite_analytic jQ α).fderiv).mono
        (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.ball_subset_ball hr_lt.le) Subset.rfl))
    exact hlin_an.mul hfd_an
  infinite_anchor := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    refine ⟨M_c * C / η, by dsimp [M_c]; positivity, fun jQ R q ζ w hq hqR hζ hw => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c₀ + c₁ * ζ idx‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ idx‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ idx‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (((norm_le_pi_norm ζ idx).trans hζ_lt.le).trans (half_le_self hr'.le))
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hζ_half : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ζ + t • Pi.single idx (1 : ℂ) ∈ Metric.ball 0 (radius / 2) := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right] at ht ⊢
      refine (pi_norm_lt_iff (half_pos hr)).mpr fun l => ?_
      rw [pi_add_smul_single_eq_update]
      by_cases hli : l = idx
      · rw [hli, Function.update_self]
        calc ‖ζ idx + t‖ ≤ ‖ζ idx‖ + ‖t‖ := norm_add_le _ _
          _ < radius' / 2 + 2 * η :=
              add_lt_add_of_le_of_lt ((norm_le_pi_norm ζ idx).trans hζ_lt.le) ht
          _ < radius / 2 := by dsimp [η]; linarith
      · simp only [Function.update_of_ne hli]
        exact ((norm_le_pi_norm ζ l).trans_lt hζ_lt).trans (by linarith)
    have htail_mem : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        chargeTail ζ + t • Pi.single m (1 : ℂ) ∈ Metric.ball 0 radius := by
      intro t ht
      have h := hζ_half t ht
      rw [Metric.mem_ball, dist_zero_right] at h ⊢
      have htail_eq : chargeTail (ζ + t • Pi.single idx (1 : ℂ)) =
          chargeTail ζ + t • Pi.single m (1 : ℂ) := by
        rw [pi_add_smul_single_eq_update, pi_add_smul_single_eq_update]
        exact chargeTail_update_tail ζ m t
      rw [← htail_eq]
      refine (pi_norm_lt_iff hr).mpr fun l => ?_
      fin_cases l <;>
        exact ((norm_le_pi_norm _ _).trans_lt h).trans (half_lt_self hr)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let G_inf : (Fin 2 → ℕ) → ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun α pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
      chargeProfileSum N (P.infinite jQ) q (ζ + t • Pi.single idx 1) w
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
          ⟨hq, hqR, Metric.ball_subset_ball (half_le_self hr.le) (hζ_half t ht),
            hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
          (0, Pi.single idx 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hprof_eq : ∀ u : ℂ, chargeProfileSum N (P.infinite jQ) q (ζ + u • Pi.single idx 1) w =
        ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
          P.infinite jQ ![a₀, a₁] q (chargeTail ζ + u • Pi.single m 1) w *
            ζ 0 ^ a₀ * ζ 1 ^ a₁ := by
      intro u
      unfold chargeProfileSum
      have htail_u : chargeTail (ζ + u • Pi.single idx 1) =
          chargeTail ζ + u • Pi.single m 1 := by
        rw [pi_add_smul_single_eq_update, pi_add_smul_single_eq_update]
        exact chargeTail_update_tail ζ m u
      have h0_u : (ζ + u • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by
        have hne : (0 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      have h1_u : (ζ + u • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 := by
        have hne : (1 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      simp_rw [htail_u, h0_u, h1_u]
    have hprof_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q (ζ + u • Pi.single idx 1) w)
          (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ + t • Pi.single m 1, w)
              (0, Pi.single m 1, 0) * ζ 0 ^ a₀ * ζ 1 ^ a₁) t := by
      intro t ht
      simp_rw [hprof_eq]
      refine hasDerivAt_finset_sum _ _ _ t fun a₀ _ => ?_
      refine hasDerivAt_finset_sum _ _ _ t fun a₁ _ => ?_
      have hd_inf : DifferentiableAt ℂ (G_inf ![a₀, a₁])
          (q, chargeTail ζ + t • Pi.single m 1, w) :=
        (P.infinite_analytic jQ ![a₀, a₁] (q, chargeTail ζ + t • Pi.single m 1, w)
          ⟨hq, htail_mem t ht, hw⟩).differentiableAt
      have hsh : HasDerivAt (fun u : ℂ => chargeTail ζ + u • Pi.single m (1 : ℂ))
          (Pi.single m 1) t := by
        simpa using ((hasDerivAt_id t).smul_const (Pi.single m (1 : ℂ))).const_add (chargeTail ζ)
      have hlin : HasDerivAt (fun u : ℂ => (q, chargeTail ζ + u • Pi.single m 1, w))
          (0, Pi.single m 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q) (hasDerivAt_prodMk hsh (hasDerivAt_const t w))
      have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
      exact (hcomp.mul_const (ζ 0 ^ a₀)).mul_const (ζ 1 ^ a₁)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
      fun t ht => ((hfr_hd t ht).sub (hprof_hd t ht)).differentiableAt.differentiableWithinAt
    have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        ‖g t‖ ≤ C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
      intro t ht
      have hb_t := hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR (hζ_half t ht) hw
      have h0_t : (ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by
        have hne : (0 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      have h1_t : (ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 := by
        have hne : (1 : Fin 5) ≠ idx := by dsimp [idx, tailIdx]; fin_cases m <;> decide
        simp [Pi.single_eq_of_ne hne]
      rwa [h0_t, h1_t] at hb_t
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c₀ + c₁ * ζ idx) * deriv g 0 =
        (c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          chargeProfileSum N (fun α q' ζ' w' =>
            (c₀ + c₁ * ζ' m) * fderiv ℂ (G_inf α) (q', ζ', w') (0, Pi.single m 1, 0)) q ζ w := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 : HasDerivAt
          (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q (ζ + u • Pi.single idx 1) w)
          (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ, w)
              (0, Pi.single m 1, 0) * ζ 0 ^ a₀ * ζ 1 ^ a₁) 0 := by
        simpa using hprof_hd 0 h0_2
      have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
            fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ, w)
              (0, Pi.single m 1, 0) * ζ 0 ^ a₀ * ζ 1 ^ a₁ := (h1.sub h2).deriv
      have htail_m : chargeTail ζ m = ζ idx := by fin_cases m <;> rfl
      rw [hd0, mul_sub]
      congr 1
      unfold chargeProfileSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      dsimp only
      rw [htail_m]; ring
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖(c₀ + c₁ * ζ idx) * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    calc ‖c₀ + c₁ * ζ idx‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
            (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
            (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring
  infinite_formal α := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := tailIdx m
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    let M_c : ℝ := ‖c₀‖ + ‖c₁‖ * radius' + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_c * C / η, hd, by dsimp [M_c]; positivity,
      fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hζ'_lt : ‖ζ'‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ'
    have hmc : ‖c₀ + c₁ * ζ' m‖ ≤ M_c := by
      calc ‖c₀ + c₁ * ζ' m‖ ≤ ‖c₀‖ + ‖c₁‖ * ‖ζ' m‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖c₀‖ + ‖c₁‖ * radius' :=
            add_le_add_right (mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ' m).trans hζ'_lt.le)
              (norm_nonneg c₁)) _
        _ ≤ M_c := by dsimp [M_c]; linarith
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries
            (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (Function.update ζ' m (ζ' m + t))) (Metric.ball 0 (4 * η)) ∧
        (c₀ + c₁ * ζ' m) *
          deriv (fun t : ℂ => chargeSeries
            (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (Function.update ζ' m (ζ' m + t))) 0 =
          chargeSeries (fun κ' =>
            c₀ * ((κ' m + 1 : ℕ) : ℂ) *
                P.formal jQ jq (Function.update ![α 0, α 1, κ' 0, κ' 1, κ' 2] idx (κ' m + 1)) w +
              c₁ * ((κ' m : ℕ) : ℂ) *
                P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' := by
      intro jq
      let C_ser : ℝ := G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
        (2 * radius) ^ (α 0 + α 1)
      obtain ⟨han, hder⟩ := chargeSeries_linear_deriv_coord m c₀ c₁ hr' hr_lt
        (C := C_ser) (by dsimp [C_ser]; positivity) hζ' fun κ' => by
          have h := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
          rw [sum_embedTail, pow_add (2 * radius), ← div_div] at h
          exact h
      refine ⟨han, ?_⟩
      rw [hder]
      unfold chargeSeries
      refine tsum_congr fun κ' => ?_
      congr 1
      dsimp only
      rw [← update_embedTail_tail α κ' m (κ' m + 1)]
    let G_inf : ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.infinite jQ α pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.infinite jQ α q (ζ' + t • Pi.single m 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
          (ζ' + t • Pi.single m 1) * q⁻¹ ^ jq
    have hinf_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.infinite jQ α q (ζ' + u • Pi.single m 1) w)
          (fderiv ℂ G_inf (q, ζ' + t • Pi.single m 1, w) (0, Pi.single m 1, 0)) t := by
      intro t ht
      have hd_inf : DifferentiableAt ℂ G_inf (q, ζ' + t • Pi.single m 1, w) :=
        (P.infinite_analytic jQ α (q, ζ' + t • Pi.single m 1, w)
          ⟨hq, zeta_shift_mem_ball hr' hr_lt m hζ' (hsub_2_4 ht), hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ' + u • Pi.single m 1, w))
          (0, Pi.single m 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single m (1 : ℂ))).const_add ζ')
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (ζ' + u • Pi.single m 1) * q⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => ?_
      simp_rw [pi_add_smul_single_eq_update]
      exact ((hser jq).1 t ht).mul analyticAt_const
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hinf_hd t ht).differentiableAt.sub
        (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c₀ + c₁ * ζ' m) * deriv g 0 =
        (c₀ + c₁ * ζ' m) * fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              c₀ * (((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx + 1 : ℕ) : ℂ) *
                  P.formal jQ jq (Function.update ![α 0, α 1, κ' 0, κ' 1, κ' 2] idx
                    ((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx + 1)) w +
                c₁ * (((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx : ℕ) : ℂ) *
                  P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq := by
      have h1 : HasDerivAt (fun u : ℂ => P.infinite jQ α q (ζ' + u • Pi.single m 1) w)
          (fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0)) 0 := by
        simpa using hinf_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => chargeSeries
          (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
          (ζ' + u • Pi.single m 1) * q⁻¹ ^ jq)
        (fun jq => deriv (fun u => chargeSeries
          (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
          (Function.update ζ' m (ζ' m + u))) 0 * q⁻¹ ^ jq) 0
        (fun jq _ => by
          simp_rw [pi_add_smul_single_eq_update]
          exact (((hser jq).1 0 h0_4).differentiableAt.hasDerivAt).mul_const (q⁻¹ ^ jq))
      have hd0 : deriv g 0 = fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0) -
          ∑ jq ∈ Finset.range J, deriv (fun u => chargeSeries
            (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
            (Function.update ζ' m (ζ' m + u))) 0 * q⁻¹ ^ jq := (h1.sub h2).deriv
      rw [hd0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [← mul_assoc, (hser jq).2]
      congr 1
      unfold chargeSeries
      refine tsum_congr fun κ' => ?_
      congr 1
      dsimp [idx, tailIdx]
      rw [embedTail_apply_tail]
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ q (ζ' + t • Pi.single m 1) w hq
        (zeta_shift_mem_ball hr' hr_lt m hζ' (hsub_2_4 ht)) hw J hJ1 hJ2)
      (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖(c₀ + c₁ * ζ' m) * fderiv ℂ G_inf (q, ζ', w) (0, Pi.single m 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    calc ‖c₀ + c₁ * ζ' m‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring

lemma hasDerivAt_chargeProfileSum_euler {a : ℕ} (b : Fin 2) (s : ℂ) (N : ℕ)
    (I : (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    let idx : Fin 5 := headIdx b
    ∃ d_val : ℂ,
      (∀ t : ℂ, AnalyticAt ℂ
        (fun u : ℂ =>
          chargeProfileSum N I q (ζ + u • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) w) t) ∧
      HasDerivAt
        (fun u : ℂ =>
          chargeProfileSum N I q (ζ + u • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) w)
        d_val 0 ∧
      s * ζ idx * d_val =
        chargeProfileSum N (fun α q' ζ' w' => s * ((α b : ℕ) : ℂ) * I α q' ζ' w') q ζ w := by
  intro idx
  have htail : ∀ u : ℂ,
      chargeTail (ζ + u • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) = chargeTail ζ := by
    intro u
    rw [pi_add_smul_single_eq_update]
    exact chargeTail_update_head ζ b _
  fin_cases b
  · dsimp [idx, headIdx] at htail ⊢
    let d_val : ℂ := ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
      I ![a₀, a₁] q (chargeTail ζ) w * ((a₀ : ℂ) * ζ 0 ^ (a₀ - 1)) * ζ 1 ^ a₁
    have hprof :
        (fun u : ℂ =>
          chargeProfileSum N I q (ζ + u • (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) w) =
        (fun u : ℂ => ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
          I ![a₀, a₁] q (chargeTail ζ) w * (ζ 0 + u) ^ a₀ * ζ 1 ^ a₁) := by
      funext u
      unfold chargeProfileSum
      rw [htail u]
      have h0 : (ζ + u • (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 + u := by simp
      have h1 : (ζ + u • (Pi.single (0 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 := by simp
      simp_rw [h0, h1]
    refine ⟨d_val, ?_, ?_, ?_⟩
    · intro t
      rw [hprof]
      refine Finset.analyticAt_fun_sum _ fun a₀ _ => ?_
      refine Finset.analyticAt_fun_sum _ fun a₁ _ => ?_
      exact (analyticAt_const.mul ((analyticAt_const.add analyticAt_id).pow a₀)).mul analyticAt_const
    · rw [hprof]
      refine hasDerivAt_finset_sum _ _ _ 0 fun a₀ _ => ?_
      refine hasDerivAt_finset_sum _ _ _ 0 fun a₁ _ => ?_
      have hu : HasDerivAt (fun u : ℂ => ζ 0 + u) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add (ζ 0)
      have hp : HasDerivAt (fun u : ℂ => (ζ 0 + u) ^ a₀)
          ((a₀ : ℂ) * (ζ 0 + (0 : ℂ)) ^ (a₀ - 1) * 1) 0 :=
        HasDerivAt.pow hu a₀
      have hpow : HasDerivAt (fun u : ℂ => (ζ 0 + u) ^ a₀) ((a₀ : ℂ) * ζ 0 ^ (a₀ - 1)) 0 :=
        hp.congr_deriv (by simp)
      exact (hpow.const_mul (I ![a₀, a₁] q (chargeTail ζ) w)).mul_const (ζ 1 ^ a₁)
    · dsimp [d_val]
      unfold chargeProfileSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rcases a₀ with _ | m
      · simp
      · dsimp only
        have hval : (![m + 1, a₁] : Fin 2 → ℕ) 0 = m + 1 := rfl
        rw [hval, Nat.add_sub_cancel, pow_succ]
        ring
  · dsimp [idx, headIdx] at htail ⊢
    let d_val : ℂ := ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
      I ![a₀, a₁] q (chargeTail ζ) w * ζ 0 ^ a₀ * ((a₁ : ℂ) * ζ 1 ^ (a₁ - 1))
    have hprof :
        (fun u : ℂ =>
          chargeProfileSum N I q (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) w) =
        (fun u : ℂ => ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
          I ![a₀, a₁] q (chargeTail ζ) w * ζ 0 ^ a₀ * (ζ 1 + u) ^ a₁) := by
      funext u
      unfold chargeProfileSum
      rw [htail u]
      have h0 : (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by simp
      have h1 : (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 + u := by simp
      simp_rw [h0, h1]
    refine ⟨d_val, ?_, ?_, ?_⟩
    · intro t
      rw [hprof]
      refine Finset.analyticAt_fun_sum _ fun a₀ _ => ?_
      refine Finset.analyticAt_fun_sum _ fun a₁ _ => ?_
      exact (analyticAt_const.mul analyticAt_const).mul ((analyticAt_const.add analyticAt_id).pow a₁)
    · rw [hprof]
      refine hasDerivAt_finset_sum _ _ _ 0 fun a₀ _ => ?_
      refine hasDerivAt_finset_sum _ _ _ 0 fun a₁ _ => ?_
      have hu : HasDerivAt (fun u : ℂ => ζ 1 + u) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add (ζ 1)
      have hp : HasDerivAt (fun u : ℂ => (ζ 1 + u) ^ a₁)
          ((a₁ : ℂ) * (ζ 1 + (0 : ℂ)) ^ (a₁ - 1) * 1) 0 :=
        HasDerivAt.pow hu a₁
      have hpow : HasDerivAt (fun u : ℂ => (ζ 1 + u) ^ a₁) ((a₁ : ℂ) * ζ 1 ^ (a₁ - 1)) 0 :=
        hp.congr_deriv (by simp)
      exact hpow.const_mul (I ![a₀, a₁] q (chargeTail ζ) w * ζ 0 ^ a₀)
    · dsimp [d_val]
      unfold chargeProfileSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rcases a₁ with _ | m
      · simp
      · dsimp only
        have hval : (![a₀, m + 1] : Fin 2 → ℕ) 1 = m + 1 := rfl
        rw [hval, Nat.add_sub_cancel, pow_succ]
        ring

lemma hasDerivAt_chargeProfileSum_shear {a : ℕ} (s : ℂ) (N : ℕ)
    (I : (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    ∃ d_val : ℂ,
      (∀ t : ℂ, AnalyticAt ℂ
        (fun u : ℂ =>
          chargeProfileSum N I q (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) w) t) ∧
      HasDerivAt
        (fun u : ℂ =>
          chargeProfileSum N I q (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) w)
        d_val 0 ∧
      s * ζ 0 * d_val =
        chargeProfileSum N (fun α q' ζ' w' =>
          if α 0 = 0 then 0
          else s * ((α 1 + 1 : ℕ) : ℂ) * I ![α 0 - 1, α 1 + 1] q' ζ' w') q ζ w := by
  have htail : ∀ u : ℂ,
      chargeTail (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) = chargeTail ζ := by
    intro u
    rw [pi_add_smul_single_eq_update]
    exact chargeTail_update_head ζ 1 _
  let d_val : ℂ := ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
    I ![a₀, a₁] q (chargeTail ζ) w * ζ 0 ^ a₀ * ((a₁ : ℂ) * ζ 1 ^ (a₁ - 1))
  have hprof :
      (fun u : ℂ =>
        chargeProfileSum N I q (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) w) =
      (fun u : ℂ => ∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
        I ![a₀, a₁] q (chargeTail ζ) w * ζ 0 ^ a₀ * (ζ 1 + u) ^ a₁) := by
    funext u
    unfold chargeProfileSum
    rw [htail u]
    have h0 : (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by simp
    have h1 : (ζ + u • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 + u := by simp
    simp_rw [h0, h1]
  refine ⟨d_val, ?_, ?_, ?_⟩
  · intro t
    rw [hprof]
    refine Finset.analyticAt_fun_sum _ fun a₀ _ => ?_
    refine Finset.analyticAt_fun_sum _ fun a₁ _ => ?_
    exact (analyticAt_const.mul analyticAt_const).mul ((analyticAt_const.add analyticAt_id).pow a₁)
  · rw [hprof]
    refine hasDerivAt_finset_sum _ _ _ 0 fun a₀ _ => ?_
    refine hasDerivAt_finset_sum _ _ _ 0 fun a₁ _ => ?_
    have hu : HasDerivAt (fun u : ℂ => ζ 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (ζ 1)
    have hp : HasDerivAt (fun u : ℂ => (ζ 1 + u) ^ a₁)
        ((a₁ : ℂ) * (ζ 1 + (0 : ℂ)) ^ (a₁ - 1) * 1) 0 :=
      HasDerivAt.pow hu a₁
    have hpow : HasDerivAt (fun u : ℂ => (ζ 1 + u) ^ a₁) ((a₁ : ℂ) * ζ 1 ^ (a₁ - 1)) 0 :=
      hp.congr_deriv (by simp)
    exact hpow.const_mul (I ![a₀, a₁] q (chargeTail ζ) w * ζ 0 ^ a₀)
  · dsimp [d_val]
    unfold chargeProfileSum
    rcases N with _ | M
    · simp
    · rw [Finset.sum_range_succ (f := fun a₀ => ∑ a₁ ∈ Finset.range (M + 1 - a₀),
          I ![a₀, a₁] q (chargeTail ζ) w * ζ 0 ^ a₀ * ((a₁ : ℂ) * ζ 1 ^ (a₁ - 1)))]
      have htop : (∑ a₁ ∈ Finset.range (M + 1 - M),
          I ![M, a₁] q (chargeTail ζ) w * ζ 0 ^ M * ((a₁ : ℂ) * ζ 1 ^ (a₁ - 1))) = 0 := by
        have h1 : M + 1 - M = 1 := by omega
        rw [h1, Finset.range_one, Finset.sum_singleton]
        simp
      rw [htop, add_zero, Finset.mul_sum]
      rw [Finset.sum_range_succ' (f := fun b₀ => ∑ b₁ ∈ Finset.range (M + 1 - b₀),
        (if (![b₀, b₁] : Fin 2 → ℕ) 0 = 0 then 0
          else s * (((![b₀, b₁] : Fin 2 → ℕ) 1 + 1 : ℕ) : ℂ) *
            I ![(![b₀, b₁] : Fin 2 → ℕ) 0 - 1, (![b₀, b₁] : Fin 2 → ℕ) 1 + 1]
              q (chargeTail ζ) w) * ζ 0 ^ b₀ * ζ 1 ^ b₁)]
      have hbot : (∑ b₁ ∈ Finset.range (M + 1 - 0),
          (if (![0, b₁] : Fin 2 → ℕ) 0 = 0 then (0 : ℂ)
            else s * (((![0, b₁] : Fin 2 → ℕ) 1 + 1 : ℕ) : ℂ) *
              I ![(![0, b₁] : Fin 2 → ℕ) 0 - 1, (![0, b₁] : Fin 2 → ℕ) 1 + 1]
                q (chargeTail ζ) w) * ζ 0 ^ 0 * ζ 1 ^ b₁) = 0 := by
        simp
      rw [hbot, add_zero]
      refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
      have ha₀_lt : a₀ < M := Finset.mem_range.mp ha₀
      have hsub1 : M + 1 - a₀ = (M - a₀) + 1 := by omega
      have hsub2 : M + 1 - (a₀ + 1) = M - a₀ := by omega
      rw [hsub1, Finset.sum_range_succ', hsub2]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have hb0 : (![a₀ + 1, b₁] : Fin 2 → ℕ) 0 = a₀ + 1 := rfl
      have hb1 : (![a₀ + 1, b₁] : Fin 2 → ℕ) 1 = b₁ := rfl
      rw [hb0, hb1]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, pow_succ]
      ring

def KernelPiece.profileEuler {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (b : Fin 2) (c : ℂ) (P : KernelPiece a radius inner room spread) :
    KernelPiece a radius' inner room spread where
  fringe j R q ζ w :=
    c * ζ (headIdx b) *
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, Pi.single (headIdx b) 1, 0)
  formal jQ jq κ w := c * ((κ (headIdx b) : ℕ) : ℂ) * P.formal jQ jq κ w
  infinite jQ α q ζ' w := c * ((α b : ℕ) : ℂ) * P.infinite jQ α q ζ' w
  fringe_analytic j R := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => c * p.2.1 (headIdx b))
        {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room} :=
      analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord (headIdx b) _)
    exact hlin_an.mul (analyticOnNhd_fderiv_fringe_zeta hr_lt P (headIdx b) j R)
  fringe_gevrey := by
    let idx : Fin 5 := headIdx b
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let M_c : ℝ := ‖c‖ * radius' + 1
    let K : ℝ := max 1 (M_c / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c‖ * ‖ζ idx‖ ≤ M_c := by
      have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ idx).trans hζ_lt.le) (norm_nonneg c)
      dsimp [M_c]; linarith
    have hfd := norm_fderiv_fringe_zeta_le hr' hr_lt P idx j R hq hqR hζ hw
      (fun ζ' hζ' => hb j R q ζ' w hq hqR hζ' hw)
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖ζ idx‖ * ‖_‖
        ≤ M_c * (G ^ (j + 1) * (j.factorial : ℝ) / η) :=
          mul_le_mul hmc hfd (norm_nonneg _) (by positivity)
      _ = (M_c / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (M_c / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ := analyticOnNhd_const.mul (P.formal_analytic jQ jq κ)
  formal_bound := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := headIdx b
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K_rad : ℝ := 1 / (1 - radius' / radius)
    have hK_rad_pos : 0 < K_rad :=
      div_pos one_pos (sub_pos.mpr ((div_lt_one hr).mpr hr_lt))
    let M_f : ℝ := (‖c‖ + 1) * K_rad
    let K : ℝ := max 1 M_f
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    let E : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)
    have hk_le : κ idx ≤ (∑ l, κ l) + 1 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)).trans (Nat.le_succ _)
    have hrad := nat_succ_div_two_radius_pow_le hr' hr_lt hk_le
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc ‖c‖ * (κ idx : ℝ) * ‖P.formal jQ jq κ w‖
        ≤ ‖c‖ * (κ idx : ℝ) * (E / (2 * radius) ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_left (hb jQ jq κ w hw) (by positivity)
      _ = (‖c‖ * E) * ((κ idx : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
      _ ≤ (‖c‖ * E) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_left hrad (by dsimp [E]; positivity)
      _ = (‖c‖ * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by ring
      _ ≤ M_f * (E / (2 * radius') ^ (∑ l, κ l)) :=
          mul_le_mul_of_nonneg_right (by dsimp [M_f]; nlinarith [hK_rad_pos])
            (by dsimp [E]; positivity)
      _ ≤ K ^ (jQ + jq + 1) * (E / (2 * radius') ^ (∑ l, κ l)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by dsimp [E]; positivity)
          exact (le_max_right 1 M_f).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
      _ = (K * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius') ^ (∑ l, κ l) := by dsimp [E]; rw [mul_pow]; ring
  inner_formal := by
    let idx : Fin 5 := headIdx b
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    let M_c : ℝ := ‖c‖ * radius' + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_c * C / η, hd, by dsimp [M_c]; positivity,
      fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c * ζ idx‖ ≤ M_c := by
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ idx).trans hζ_lt.le) (norm_nonneg c)
      dsimp [M_c]; linarith
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) (Metric.ball 0 (4 * η)) ∧
        (c * ζ idx) *
          deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + t))) 0 =
          chargeSeries (fun κ => c * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ := by
      intro jq
      obtain ⟨han, hder⟩ := chargeSeries_linear_deriv_coord idx 0 c hr' hr_lt
        (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
        hζ (fun κ => hfb jQ jq κ w hw)
      refine ⟨han, ?_⟩
      simpa using hder
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + t • Pi.single idx 1) * q⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
          ⟨hq, hqR, zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht), hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
          (0, Pi.single idx 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + u • Pi.single idx 1) * q⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => ?_
      simp_rw [pi_add_smul_single_eq_update]
      exact ((hser jq).1 t ht).mul analyticAt_const
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c * ζ idx) * deriv g 0 =
        c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ => c * ((κ idx : ℕ) : ℂ) * P.formal jQ jq κ w) ζ * q⁻¹ ^ jq := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (ζ + u • Pi.single idx 1) * q⁻¹ ^ jq)
        (fun jq => deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (Function.update ζ idx (ζ idx + u))) 0 * q⁻¹ ^ jq) 0
        (fun jq _ => by
          simp_rw [pi_add_smul_single_eq_update]
          exact (((hser jq).1 0 h0_4).differentiableAt.hasDerivAt).mul_const (q⁻¹ ^ jq))
      have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          ∑ jq ∈ Finset.range J, deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ idx (ζ idx + u))) 0 * q⁻¹ ^ jq := (h1.sub h2).deriv
      rw [hd0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [← mul_assoc, (hser jq).2]
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR
        (zeta_shift_mem_ball hr' hr_lt idx hζ (hsub_2_4 ht)) hw J hJ1 hJ2)
      (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    calc ‖c * ζ idx‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
  infinite_analytic jQ α :=
    analyticOnNhd_const.mul ((P.infinite_analytic jQ α).mono
      (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.ball_subset_ball hr_lt.le) Subset.rfl)))
  infinite_anchor := by
    have hr : 0 < radius := hr'.trans hr_lt
    let idx : Fin 5 := headIdx b
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let κ_r : ℝ := min (1 / 2) ((radius - radius') / (4 * radius'))
    have hκ_r : 0 < κ_r := lt_min (by norm_num) (div_pos (sub_pos.mpr hr_lt) (by positivity))
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    let C' : ℝ := (‖c‖ + 1) * (2 : ℝ) ^ N / κ_r * C
    have hC' : 0 < C' := by dsimp [C']; positivity
    refine ⟨C', hC', fun jQ R q ζ w hq hqR hζ hw => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hmax_nn : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_of_le_left (norm_nonneg _)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    by_cases hζ0 : ζ idx = 0
    · obtain ⟨d_val, _, _, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_euler b c N (P.infinite jQ) q ζ w
      have hzero : c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
          chargeProfileSum N (fun α q' ζ' w' => c * ((α b : ℕ) : ℂ) * P.infinite jQ α q' ζ' w')
            q ζ w = 0 := by
        rw [← hprof_id, hζ0]; ring
      change ‖c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
      rw [hzero, norm_zero]
      positivity
    · have hnorm_pos : 0 < ‖ζ idx‖ := norm_pos_iff.mpr hζ0
      have hζ_lt : ‖ζ‖ < radius' / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have hidx_lt : ‖ζ idx‖ < radius' / 2 := (norm_le_pi_norm ζ idx).trans_lt hζ_lt
      have hidx_le_max : ‖ζ idx‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := by
        fin_cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      let η_a : ℝ := κ_r * ‖ζ idx‖
      have hη_a : 0 < η_a := mul_pos hκ_r hnorm_pos
      have h2η_le_norm : 2 * η_a ≤ ‖ζ idx‖ := by
        have : κ_r ≤ 1 / 2 := min_le_left _ _
        dsimp [η_a]; nlinarith
      have h2η_lt_rad : 2 * η_a < (radius - radius') / 2 := by
        have h1 : κ_r ≤ (radius - radius') / (4 * radius') := min_le_right _ _
        calc 2 * η_a = 2 * κ_r * ‖ζ idx‖ := by dsimp [η_a]; ring
          _ ≤ 2 * ((radius - radius') / (4 * radius')) * (radius' / 2) := by
              have := mul_le_mul h1 hidx_lt.le hnorm_pos.le
                (div_nonneg (sub_nonneg.mpr hr_lt.le) (by positivity))
              linarith
          _ = (radius - radius') / 4 := by field_simp [hr'.ne']
          _ < (radius - radius') / 2 := by linarith
      have hζ_half : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          ζ + t • Pi.single idx (1 : ℂ) ∈ Metric.ball 0 (radius / 2) := by
        intro t ht
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢
        refine (pi_norm_lt_iff (half_pos hr)).mpr fun l => ?_
        rw [pi_add_smul_single_eq_update]
        by_cases hli : l = idx
        · rw [hli, Function.update_self]
          calc ‖ζ idx + t‖ ≤ ‖ζ idx‖ + ‖t‖ := norm_add_le _ _
            _ < radius' / 2 + 2 * η_a := add_lt_add hidx_lt ht
            _ < radius / 2 := by linarith
        · simp only [Function.update_of_ne hli]
          exact ((norm_le_pi_norm ζ l).trans_lt hζ_lt).trans (by linarith)
      obtain ⟨d_val, hprof_an, hprof_hd0, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_euler b c N (P.infinite jQ) q ζ w
      let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single idx 1) w -
        chargeProfileSum N (P.infinite jQ) q (ζ + t • Pi.single idx 1) w
      have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
            (fderiv ℂ G_fr (q, ζ + t • Pi.single idx 1, w) (0, Pi.single idx 1, 0)) t := by
        intro t ht
        have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single idx 1, w) :=
          (P.fringe_analytic jQ R (q, ζ + t • Pi.single idx 1, w)
            ⟨hq, hqR, Metric.ball_subset_ball (half_le_self hr.le) (hζ_half t ht),
              hw⟩).differentiableAt
        have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single idx 1, w))
            (0, Pi.single idx 1, 0) t :=
          hasDerivAt_prodMk (hasDerivAt_const t q)
            (hasDerivAt_prodMk
              (by simpa using ((hasDerivAt_id t).smul_const (Pi.single idx (1 : ℂ))).const_add ζ)
              (hasDerivAt_const t w))
        exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
      have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η_a)) := fun t ht =>
        ((hfr_hd t ht).differentiableAt.sub
          (hprof_an t).differentiableAt).differentiableWithinAt
      have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          ‖g t‖ ≤ C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
            ((2 : ℝ) ^ N * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) := by
        intro t ht
        have ht_lt : ‖t‖ < 2 * η_a := by simpa [Metric.mem_ball, dist_zero_right] using ht
        have ht_max : ‖t‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := ht_lt.le.trans (h2η_le_norm.trans hidx_le_max)
        have hmax_t :
            max ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1‖ ≤
              2 * max ‖ζ 0‖ ‖ζ 1‖ := by
          refine max_le ?_ ?_
          · calc ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ≤ ‖ζ 0‖ + ‖t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 0‖ := by
                  simpa using norm_add_le (ζ 0) (t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 0)
              _ ≤ max ‖ζ 0‖ ‖ζ 1‖ + ‖t‖ := by
                  refine add_le_add (le_max_left _ _) ?_
                  rw [norm_mul]
                  have : ‖(Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 0‖ ≤ 1 := by
                    by_cases h0 : (0 : Fin 5) = idx <;> simp [h0]
                  exact mul_le_of_le_one_right (norm_nonneg t) this
              _ ≤ 2 * max ‖ζ 0‖ ‖ζ 1‖ := by linarith
          · calc ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1‖
                ≤ ‖ζ 1‖ + ‖t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 1‖ := by
                  simpa using norm_add_le (ζ 1) (t * (Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 1)
              _ ≤ max ‖ζ 0‖ ‖ζ 1‖ + ‖t‖ := by
                  refine add_le_add (le_max_right _ _) ?_
                  rw [norm_mul]
                  have : ‖(Pi.single idx (1 : ℂ) : Fin 5 → ℂ) 1‖ ≤ 1 := by
                    by_cases h1 : (1 : Fin 5) = idx <;> simp [h1]
                  exact mul_le_of_le_one_right (norm_nonneg t) this
              _ ≤ 2 * max ‖ζ 0‖ ‖ζ 1‖ := by linarith
        have hb_t := hb jQ R q (ζ + t • Pi.single idx 1) w hq hqR (hζ_half t ht) hw
        refine hb_t.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hpow1 :
            max ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single idx (1 : ℂ) : Fin 5 → ℂ)) 1‖ ^ N ≤
              (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := by
          calc _ ≤ (2 * max ‖ζ 0‖ ‖ζ 1‖) ^ N := pow_le_pow_left₀ (by positivity) hmax_t N
            _ = (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := mul_pow _ _ _
        have hpow2 : R⁻¹ ^ N ≤ (2 : ℝ) ^ N * R⁻¹ ^ N := by
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
          simpa using mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ R⁻¹ ^ N)
        linarith
      have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η_a) := Metric.mem_ball_self (by positivity)
      have h1_0 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single idx 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have htarget : c * ζ idx * deriv g 0 =
          c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) -
            chargeProfileSum N
              (fun α q' ζ' w' => c * ((α b : ℕ) : ℂ) * P.infinite jQ α q' ζ' w') q ζ w := by
        have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - d_val :=
          (h1_0.sub hprof_hd0).deriv
        rw [hd0, mul_sub, hprof_id]
      have hcauchy := norm_deriv_le_of_doubled_ball hη_a hg_diff hg_bound
        (Metric.mem_ball_self hη_a)
      have hnorm_eq := congrArg norm htarget.symm
      change ‖c * ζ idx * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single idx 1, 0) - _‖ ≤ _
      rw [hnorm_eq, norm_mul, norm_mul]
      calc ‖c‖ * ‖ζ idx‖ * ‖deriv g 0‖
          ≤ (‖c‖ + 1) * ‖ζ idx‖ *
              ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
                ((2 : ℝ) ^ N * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N))) / (κ_r * ‖ζ idx‖)) := by
            refine mul_le_mul ?_ hcauchy (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) hnorm_pos.le
        _ = C' * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
              (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
            dsimp [C']
            field_simp [hκ_r.ne', hnorm_pos.ne']
  infinite_formal α := by
    let idx : Fin 5 := headIdx b
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
    let M_α : ℝ := ‖c‖ * (α b : ℝ) + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_α * C, hd, by dsimp [M_α]; positivity,
      fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
    have hidx_eq : ∀ κ' : Fin 3 → ℕ,
        (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx = α b := by
      intro κ'; fin_cases b <;> rfl
    have hfactor : c * ((α b : ℕ) : ℂ) * P.infinite jQ α q ζ' w -
          (∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' =>
              c * (((![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) idx : ℕ) : ℂ) *
                P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
        (c * ((α b : ℕ) : ℂ)) * (P.infinite jQ α q ζ' w -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
              ζ' * q⁻¹ ^ jq) := by
      simp_rw [hidx_eq, ← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
    rw [hfactor, norm_mul]
    have hmc : ‖c * ((α b : ℕ) : ℂ)‖ ≤ M_α := by
      rw [norm_mul, Complex.norm_natCast]
      dsimp [M_α]; linarith
    calc ‖c * ((α b : ℕ) : ℂ)‖ * ‖_‖
        ≤ M_α * (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
          mul_le_mul hmc
            (hb jQ q ζ' w hq (Metric.ball_subset_ball hr_lt.le hζ') hw J hJ1 hJ2)
            (norm_nonneg _) (by positivity)
      _ = (M_α * C) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring

def KernelPiece.profileShear {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (c : ℂ) (P : KernelPiece a radius inner room spread) :
    KernelPiece a radius' inner room spread where
  fringe j R q ζ w :=
    c * ζ 0 *
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, Pi.single 1 1, 0)
  formal jQ jq κ w :=
    if κ 0 = 0 then 0
    else c * ((κ 1 + 1 : ℕ) : ℂ) *
      P.formal jQ jq (Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)) w
  infinite jQ α q ζ' w :=
    if α 0 = 0 then 0
    else c * ((α 1 + 1 : ℕ) : ℂ) * P.infinite jQ ![α 0 - 1, α 1 + 1] q ζ' w
  fringe_analytic j R := by
    have hlin_an : AnalyticOnNhd ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => c * p.2.1 0)
        {p | p.1 ∈ inner ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius' ∧ p.2.2 ∈ room} :=
      analyticOnNhd_const.mul (analyticOnNhd_snd_fst_coord 0 _)
    exact hlin_an.mul (analyticOnNhd_fderiv_fringe_zeta hr_lt P 1 j R)
  fringe_gevrey := by
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let M_c : ℝ := ‖c‖ * radius' + 1
    let K : ℝ := max 1 (M_c / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c‖ * ‖ζ 0‖ ≤ M_c := by
      have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ 0).trans hζ_lt.le) (norm_nonneg c)
      dsimp [M_c]; linarith
    have hfd := norm_fderiv_fringe_zeta_le hr' hr_lt P 1 j R hq hqR hζ hw
      (fun ζ' hζ' => hb j R q ζ' w hq hqR hζ' hw)
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖ζ 0‖ * ‖_‖
        ≤ M_c * (G ^ (j + 1) * (j.factorial : ℝ) / η) :=
          mul_le_mul hmc hfd (norm_nonneg _) (by positivity)
      _ = (M_c / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (M_c / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ := by
    split_ifs
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const.mul (P.formal_analytic jQ jq _)
  formal_bound := by
    have hr : 0 < radius := hr'.trans hr_lt
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K_rad : ℝ := 1 / (1 - radius' / radius)
    have hK_rad_pos : 0 < K_rad :=
      div_pos one_pos (sub_pos.mpr ((div_lt_one hr).mpr hr_lt))
    let M_f : ℝ := (‖c‖ + 1) * K_rad
    let K : ℝ := max 1 M_f
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    split_ifs with hκ0
    · simp only [norm_zero]; positivity
    · let E : ℝ := G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)
      let κ' : Fin 5 → ℕ := Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)
      have hsum_eq : (∑ l, κ' l) = ∑ l, κ l := by
        dsimp [κ']
        simp [Fin.sum_univ_five]
        omega
      have hk_le : κ 1 + 1 ≤ (∑ l, κ l) + 1 :=
        Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)) 1
      have hrad := nat_succ_div_two_radius_pow_le hr' hr_lt hk_le
      have hb' := hb jQ jq κ' w hw
      rw [hsum_eq] at hb'
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖c‖ * ((κ 1 + 1 : ℕ) : ℝ) * ‖P.formal jQ jq κ' w‖
          ≤ ‖c‖ * ((κ 1 + 1 : ℕ) : ℝ) * (E / (2 * radius) ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = (‖c‖ * E) * (((κ 1 + 1 : ℕ) : ℝ) / (2 * radius) ^ (∑ l, κ l)) := by ring
        _ ≤ (‖c‖ * E) * (K_rad / (2 * radius') ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_left hrad (by dsimp [E]; positivity)
        _ = (‖c‖ * K_rad) * (E / (2 * radius') ^ (∑ l, κ l)) := by ring
        _ ≤ M_f * (E / (2 * radius') ^ (∑ l, κ l)) :=
            mul_le_mul_of_nonneg_right (by dsimp [M_f]; nlinarith [hK_rad_pos])
              (by dsimp [E]; positivity)
        _ ≤ K ^ (jQ + jq + 1) * (E / (2 * radius') ^ (∑ l, κ l)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by dsimp [E]; positivity)
            exact (le_max_right 1 M_f).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
        _ = (K * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
              (2 * radius') ^ (∑ l, κ l) := by dsimp [E]; rw [mul_pow]; ring
  inner_formal := by
    have hr : 0 < radius := hr'.trans hr_lt
    let η : ℝ := (radius - radius') / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
    obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
    let M_c : ℝ := ‖c‖ * radius' + 1
    refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
    obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
    refine ⟨d, M_c * C / η, hd, by dsimp [M_c]; positivity,
      fun jQ R q ζ w hq hqR hζ hw J hJ1 hJ2 => ?_⟩
    have hζ_lt : ‖ζ‖ < radius' := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hmc : ‖c * ζ 0‖ ≤ M_c := by
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm ζ 0).trans hζ_lt.le) (norm_nonneg c)
      dsimp [M_c]; linarith
    have hmargin : radius' + 4 * η < 2 * radius := by dsimp [η]; linarith
    have hser : ∀ jq : ℕ,
        AnalyticOnNhd ℂ
          (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ 1 (ζ 1 + t))) (Metric.ball 0 (4 * η)) ∧
        (c * ζ 0) *
          deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ 1 (ζ 1 + t))) 0 =
          chargeSeries (fun κ =>
            if κ 0 = 0 then 0
            else c * ((κ 1 + 1 : ℕ) : ℂ) *
              P.formal jQ jq (Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)) w)
            ζ := by
      intro jq
      obtain ⟨han, hder⟩ := chargeSeries_slice_zeta (1 : Fin 5) hη
        (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
        (by positivity : 0 < 2 * radius) hζ hmargin (fun κ => hfb jQ jq κ w hw)
      refine ⟨han, ?_⟩
      rw [hder, mul_assoc, chargeSeries_mul_coord, chargeSeries_const_mul]
      unfold chargeSeries
      refine tsum_congr fun κ => ?_
      congr 1
      by_cases hκ0 : κ 0 = 0
      · simp [hκ0]
      · simp only [hκ0, ite_false]
        have h10 : Function.update κ 0 (κ 0 - 1) 1 = κ 1 :=
          Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0) _ _
        rw [h10, mul_assoc]
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single 1 1) w -
      ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + t • Pi.single 1 1) * q⁻¹ ^ jq
    have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
        HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
          (fderiv ℂ G_fr (q, ζ + t • Pi.single 1 1, w) (0, Pi.single 1 1, 0)) t := by
      intro t ht
      have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single 1 1, w) :=
        (P.fringe_analytic jQ R (q, ζ + t • Pi.single 1 1, w)
          ⟨hq, hqR, zeta_shift_mem_ball hr' hr_lt 1 hζ (hsub_2_4 ht), hw⟩).differentiableAt
      have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single 1 1, w))
          (0, Pi.single 1 1, 0) t :=
        hasDerivAt_prodMk (hasDerivAt_const t q)
          (hasDerivAt_prodMk
            (by simpa using ((hasDerivAt_id t).smul_const (Pi.single (1 : Fin 5) (1 : ℂ))).const_add ζ)
            (hasDerivAt_const t w))
      exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
    have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
        AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => P.formal jQ jq κ w) (ζ + u • Pi.single 1 1) * q⁻¹ ^ jq) t := by
      intro t ht
      refine Finset.analyticAt_fun_sum _ fun jq _ => ?_
      simp_rw [pi_add_smul_single_eq_update]
      exact ((hser jq).1 t ht).mul analyticAt_const
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
      ((hfr_hd t ht).differentiableAt.sub
        (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
    have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
    have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
    have htarget : (c * ζ 0) * deriv g 0 =
        c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
          ∑ jq ∈ Finset.range J,
            chargeSeries (fun κ =>
              if κ 0 = 0 then 0
              else c * ((κ 1 + 1 : ℕ) : ℂ) *
                P.formal jQ jq (Function.update (Function.update κ 0 (κ 0 - 1)) 1 (κ 1 + 1)) w)
              ζ * q⁻¹ ^ jq := by
      have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have h2 := hasDerivAt_finset_sum (Finset.range J)
        (fun jq u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (ζ + u • Pi.single 1 1) * q⁻¹ ^ jq)
        (fun jq => deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
          (Function.update ζ 1 (ζ 1 + u))) 0 * q⁻¹ ^ jq) 0
        (fun jq _ => by
          simp_rw [pi_add_smul_single_eq_update]
          exact (((hser jq).1 0 h0_4).differentiableAt.hasDerivAt).mul_const (q⁻¹ ^ jq))
      have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
          ∑ jq ∈ Finset.range J, deriv (fun u => chargeSeries (fun κ => P.formal jQ jq κ w)
            (Function.update ζ 1 (ζ 1 + u))) 0 * q⁻¹ ^ jq := (h1.sub h2).deriv
      rw [hd0, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun jq _ => ?_
      rw [← mul_assoc, (hser jq).2]
    have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
      (fun t ht => hb jQ R q (ζ + t • Pi.single 1 1) w hq hqR
        (zeta_shift_mem_ball hr' hr_lt 1 hζ (hsub_2_4 ht)) hw J hJ1 hJ2)
      (Metric.mem_ball_self hη)
    have hnorm_eq := congrArg norm htarget.symm
    change ‖c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - _‖ ≤ _
    rw [hnorm_eq, norm_mul]
    calc ‖c * ζ 0‖ * ‖deriv g 0‖
        ≤ M_c * ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η) :=
          mul_le_mul hmc hcauchy (norm_nonneg _) (by positivity)
      _ = (M_c * C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring
  infinite_analytic jQ α := by
    split_ifs
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const.mul ((P.infinite_analytic jQ _).mono
        (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.ball_subset_ball hr_lt.le) Subset.rfl)))
  infinite_anchor := by
    have hr : 0 < radius := hr'.trans hr_lt
    obtain ⟨G, hG, ha⟩ := P.infinite_anchor
    let κ_r : ℝ := min (1 / 2) ((radius - radius') / (4 * radius'))
    have hκ_r : 0 < κ_r := lt_min (by norm_num) (div_pos (sub_pos.mpr hr_lt) (by positivity))
    refine ⟨G, hG, fun N => ?_⟩
    obtain ⟨C, hC, hb⟩ := ha N
    let C' : ℝ := (‖c‖ + 1) * (2 : ℝ) ^ N / κ_r * C
    have hC' : 0 < C' := by dsimp [C']; positivity
    refine ⟨C', hC', fun jQ R q ζ w hq hqR hζ hw => ?_⟩
    have hR : 0 < R := pos_of_norm_lt_mul hsp hqR
    have hmax_nn : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_of_le_left (norm_nonneg _)
    let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
      fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
    by_cases hζ0 : ζ 0 = 0
    · obtain ⟨d_val, _, _, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_shear c N (P.infinite jQ) q ζ w
      have hzero : c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
          chargeProfileSum N (fun α q' ζ' w' =>
            if α 0 = 0 then 0
            else c * ((α 1 + 1 : ℕ) : ℂ) *
              P.infinite jQ ![α 0 - 1, α 1 + 1] q' ζ' w') q ζ w = 0 := by
        rw [← hprof_id, hζ0]; ring
      change ‖c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - _‖ ≤ _
      rw [hzero, norm_zero]
      positivity
    · have hnorm_pos : 0 < ‖ζ 0‖ := norm_pos_iff.mpr hζ0
      have hζ_lt : ‖ζ‖ < radius' / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have h0_lt : ‖ζ 0‖ < radius' / 2 := (norm_le_pi_norm ζ 0).trans_lt hζ_lt
      have h0_le_max : ‖ζ 0‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_left _ _
      let η_a : ℝ := κ_r * ‖ζ 0‖
      have hη_a : 0 < η_a := mul_pos hκ_r hnorm_pos
      have h2η_le_norm : 2 * η_a ≤ ‖ζ 0‖ := by
        have : κ_r ≤ 1 / 2 := min_le_left _ _
        dsimp [η_a]; nlinarith
      have h2η_lt_rad : 2 * η_a < (radius - radius') / 2 := by
        have h1 : κ_r ≤ (radius - radius') / (4 * radius') := min_le_right _ _
        calc 2 * η_a = 2 * κ_r * ‖ζ 0‖ := by dsimp [η_a]; ring
          _ ≤ 2 * ((radius - radius') / (4 * radius')) * (radius' / 2) := by
              have := mul_le_mul h1 h0_lt.le hnorm_pos.le
                (div_nonneg (sub_nonneg.mpr hr_lt.le) (by positivity))
              linarith
          _ = (radius - radius') / 4 := by field_simp [hr'.ne']
          _ < (radius - radius') / 2 := by linarith
      have hζ_half : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          ζ + t • Pi.single (1 : Fin 5) (1 : ℂ) ∈ Metric.ball 0 (radius / 2) := by
        intro t ht
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢
        refine (pi_norm_lt_iff (half_pos hr)).mpr fun l => ?_
        rw [pi_add_smul_single_eq_update]
        by_cases hli : l = 1
        · rw [hli, Function.update_self]
          calc ‖ζ 1 + t‖ ≤ ‖ζ 1‖ + ‖t‖ := norm_add_le _ _
            _ < radius' / 2 + 2 * η_a := add_lt_add ((norm_le_pi_norm ζ 1).trans_lt hζ_lt) ht
            _ < radius / 2 := by linarith
        · simp only [Function.update_of_ne hli]
          exact ((norm_le_pi_norm ζ l).trans_lt hζ_lt).trans (by linarith)
      obtain ⟨d_val, hprof_an, hprof_hd0, hprof_id⟩ :=
        hasDerivAt_chargeProfileSum_shear c N (P.infinite jQ) q ζ w
      let g : ℂ → ℂ := fun t => P.fringe jQ R q (ζ + t • Pi.single 1 1) w -
        chargeProfileSum N (P.infinite jQ) q (ζ + t • Pi.single 1 1) w
      have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
            (fderiv ℂ G_fr (q, ζ + t • Pi.single 1 1, w) (0, Pi.single 1 1, 0)) t := by
        intro t ht
        have hd_fr : DifferentiableAt ℂ G_fr (q, ζ + t • Pi.single 1 1, w) :=
          (P.fringe_analytic jQ R (q, ζ + t • Pi.single 1 1, w)
            ⟨hq, hqR, Metric.ball_subset_ball (half_le_self hr.le) (hζ_half t ht),
              hw⟩).differentiableAt
        have hlin : HasDerivAt (fun u : ℂ => (q, ζ + u • Pi.single 1 1, w))
            (0, Pi.single 1 1, 0) t :=
          hasDerivAt_prodMk (hasDerivAt_const t q)
            (hasDerivAt_prodMk
              (by simpa using ((hasDerivAt_id t).smul_const (Pi.single (1 : Fin 5) (1 : ℂ))).const_add ζ)
              (hasDerivAt_const t w))
        exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
      have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η_a)) := fun t ht =>
        ((hfr_hd t ht).differentiableAt.sub
          (hprof_an t).differentiableAt).differentiableWithinAt
      have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η_a),
          ‖g t‖ ≤ C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
            ((2 : ℝ) ^ N * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) := by
        intro t ht
        have ht_lt : ‖t‖ < 2 * η_a := by simpa [Metric.mem_ball, dist_zero_right] using ht
        have ht_max : ‖t‖ ≤ max ‖ζ 0‖ ‖ζ 1‖ := ht_lt.le.trans (h2η_le_norm.trans h0_le_max)
        have hmax_t :
            max ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1‖ ≤
              2 * max ‖ζ 0‖ ‖ζ 1‖ := by
          refine max_le ?_ ?_
          · have h0_eq : (ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0 = ζ 0 := by simp
            rw [h0_eq]
            linarith [le_max_left ‖ζ 0‖ ‖ζ 1‖, norm_nonneg (ζ 0)]
          · have h1_eq : (ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1 = ζ 1 + t := by
              simp
            rw [h1_eq]
            calc ‖ζ 1 + t‖ ≤ ‖ζ 1‖ + ‖t‖ := norm_add_le _ _
              _ ≤ max ‖ζ 0‖ ‖ζ 1‖ + max ‖ζ 0‖ ‖ζ 1‖ := add_le_add (le_max_right _ _) ht_max
              _ = 2 * max ‖ζ 0‖ ‖ζ 1‖ := by ring
        have hb_t := hb jQ R q (ζ + t • Pi.single 1 1) w hq hqR (hζ_half t ht) hw
        refine hb_t.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hpow1 :
            max ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 0‖
                ‖(ζ + t • (Pi.single (1 : Fin 5) (1 : ℂ) : Fin 5 → ℂ)) 1‖ ^ N ≤
              (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := by
          calc _ ≤ (2 * max ‖ζ 0‖ ‖ζ 1‖) ^ N := pow_le_pow_left₀ (by positivity) hmax_t N
            _ = (2 : ℝ) ^ N * max ‖ζ 0‖ ‖ζ 1‖ ^ N := mul_pow _ _ _
        have hpow2 : R⁻¹ ^ N ≤ (2 : ℝ) ^ N * R⁻¹ ^ N := by
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
          simpa using mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ R⁻¹ ^ N)
        linarith
      have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η_a) := Metric.mem_ball_self (by positivity)
      have h1_0 : HasDerivAt (fun u : ℂ => P.fringe jQ R q (ζ + u • Pi.single 1 1) w)
          (fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0)) 0 := by
        simpa using hfr_hd 0 h0_2
      have htarget : c * ζ 0 * deriv g 0 =
          c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) -
            chargeProfileSum N (fun α q' ζ' w' =>
              if α 0 = 0 then 0
              else c * ((α 1 + 1 : ℕ) : ℂ) *
                P.infinite jQ ![α 0 - 1, α 1 + 1] q' ζ' w') q ζ w := by
        have hd0 : deriv g 0 = fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - d_val :=
          (h1_0.sub hprof_hd0).deriv
        rw [hd0, mul_sub, hprof_id]
      have hcauchy := norm_deriv_le_of_doubled_ball hη_a hg_diff hg_bound
        (Metric.mem_ball_self hη_a)
      have hnorm_eq := congrArg norm htarget.symm
      change ‖c * ζ 0 * fderiv ℂ G_fr (q, ζ, w) (0, Pi.single 1 1, 0) - _‖ ≤ _
      rw [hnorm_eq, norm_mul, norm_mul]
      calc ‖c‖ * ‖ζ 0‖ * ‖deriv g 0‖
          ≤ (‖c‖ + 1) * ‖ζ 0‖ *
              ((C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
                ((2 : ℝ) ^ N * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N))) / (κ_r * ‖ζ 0‖)) := by
            refine mul_le_mul ?_ hcauchy (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) hnorm_pos.le
        _ = C' * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
              (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by
            dsimp [C']
            field_simp [hκ_r.ne', hnorm_pos.ne']
  infinite_formal α := by
    by_cases hα0 : α 0 = 0
    · refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨1, 1, one_pos, one_pos,
        fun jQ q ζ' w _ _ _ J _ _ => ?_⟩⟩
      simp only [Matrix.cons_val_zero, hα0, ite_true, chargeSeries, zero_mul, tsum_zero,
        Finset.sum_const_zero, sub_self, norm_zero]
      positivity
    · obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal ![α 0 - 1, α 1 + 1]
      let M_α : ℝ := ‖c‖ * ((α 1 + 1 : ℕ) : ℝ) + 1
      refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
      obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
      refine ⟨d, M_α * C, hd, by dsimp [M_α]; positivity,
        fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
      have hupd_emb : ∀ κ' : Fin 3 → ℕ,
          Function.update (Function.update (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ)
            0 (α 0 - 1)) 1 (α 1 + 1) =
            ![α 0 - 1, α 1 + 1, κ' 0, κ' 1, κ' 2] := by
        intro κ'; funext l; fin_cases l <;> rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hα0, ite_false]
      simp_rw [hupd_emb]
      have hfactor : c * ((α 1 + 1 : ℕ) : ℂ) * P.infinite jQ ![α 0 - 1, α 1 + 1] q ζ' w -
            (∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' =>
                c * ((α 1 + 1 : ℕ) : ℂ) *
                  P.formal jQ jq ![α 0 - 1, α 1 + 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) =
          (c * ((α 1 + 1 : ℕ) : ℂ)) * (P.infinite jQ ![α 0 - 1, α 1 + 1] q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' =>
                P.formal jQ jq ![α 0 - 1, α 1 + 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq) := by
        simp_rw [← chargeSeries_const_mul, mul_assoc, ← Finset.mul_sum, mul_sub]
      rw [hfactor, norm_mul]
      have hmc : ‖c * ((α 1 + 1 : ℕ) : ℂ)‖ ≤ M_α := by
        rw [norm_mul, Complex.norm_natCast]
        dsimp [M_α]; linarith
      calc ‖c * ((α 1 + 1 : ℕ) : ℂ)‖ * ‖_‖
          ≤ M_α * (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) :=
            mul_le_mul hmc
              (hb jQ q ζ' w hq (Metric.ball_subset_ball hr_lt.le hζ') hw J hJ1 hJ2)
              (norm_nonneg _) (by positivity)
        _ = (M_α * C) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring

def filterSnd {ι' α : Type*} [DecidableEq ι'] (L : List (ι' × α)) (π' : ι') : List α :=
  L.filterMap (fun e => if e.1 = π' then some e.2 else none)

lemma filterSnd_eq_nil_of_not_mem {ι' α : Type*} [DecidableEq ι']
    (L : List (ι' × α)) {π' : ι'} (h : π' ∉ (L.map Prod.fst).toFinset) :
    filterSnd L π' = [] := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or] at h
    have hne : e.1 ≠ π' := Ne.symm h.1
    have hcons : filterSnd (e :: rest) π' = filterSnd rest π' := by
      simp [filterSnd, hne]
    rw [hcons]
    exact ih h.2

lemma sum_filterSnd_list {ι' α : Type*} [DecidableEq ι'] (L : List (ι' × α))
    (W : ι' → ℂ) (eval : α → ℂ) :
    ∑ π' ∈ (L.map Prod.fst).toFinset, W π' * ((filterSnd L π').map eval).sum =
      (L.map (fun e => W e.1 * eval e.2)).sum := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    let F := (rest.map Prod.fst).toFinset
    have hF_eq : (((e :: rest).map Prod.fst).toFinset) = insert e.1 F := by
      simp [F]
    rw [hF_eq, List.map_cons, List.sum_cons]
    by_cases he : e.1 ∈ F
    · rw [Finset.insert_eq_of_mem he]
      have hsplit : ∀ π' ∈ F,
          W π' * ((filterSnd (e :: rest) π').map eval).sum =
            (if π' = e.1 then W e.1 * eval e.2 else 0) +
              W π' * ((filterSnd rest π').map eval).sum := by
        intro π' _
        by_cases hπ : π' = e.1
        · subst hπ
          simp only [filterSnd, List.filterMap_cons, ite_true, List.map_cons, List.sum_cons]
          ring
        · have hne : e.1 ≠ π' := Ne.symm hπ
          simp [filterSnd, hπ, hne]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' F e.1]
      simp only [he, ite_true]
      dsimp only [F]
      rw [ih]
    · rw [Finset.sum_insert he]
      have hhead : W e.1 * ((filterSnd (e :: rest) e.1).map eval).sum = W e.1 * eval e.2 := by
        have hnil : filterSnd rest e.1 = [] := filterSnd_eq_nil_of_not_mem rest he
        have hcons : filterSnd (e :: rest) e.1 = e.2 :: filterSnd rest e.1 := by
          simp [filterSnd]
        rw [hcons, hnil, List.map_singleton, List.sum_singleton]
      have htail : ∑ π' ∈ F, W π' * ((filterSnd (e :: rest) π').map eval).sum =
          ∑ π' ∈ F, W π' * ((filterSnd rest π').map eval).sum := by
        refine Finset.sum_congr rfl fun π' hπ' => ?_
        have hne : e.1 ≠ π' := fun h => he (h ▸ hπ')
        have hcons : filterSnd (e :: rest) π' = filterSnd rest π' := by
          simp [filterSnd, hne]
        rw [hcons]
      rw [hhead, htail, ih]

lemma list_sum_map_flatMap {ι β : Type*} (M : List ι) (emit : ι → List β)
    (f : β → ℂ) :
    ((M.flatMap emit).map f).sum = (M.map (fun x => ((emit x).map f).sum)).sum := by
  induction M with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

lemma sum_filterSnd_flatMap {ι ι' α : Type*} [DecidableEq ι']
    (S : Finset ι) (emit : ι → List (ι' × α)) (W : ι' → ℂ) (eval : α → ℂ) :
    ∑ π' ∈ ((S.toList.flatMap emit).map Prod.fst).toFinset,
        W π' * ((filterSnd (S.toList.flatMap emit) π').map eval).sum =
      ∑ π ∈ S, ((emit π).map (fun e => W e.1 * eval e.2)).sum := by
  rw [sum_filterSnd_list, list_sum_map_flatMap]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma list_sum_mul_const {α : Type*} (M : List α) (f : α → ℂ) (c : ℂ) :
    (M.map f).sum * c = (M.map (fun x => f x * c)).sum := by
  induction M with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, ih]

lemma finset_sum_list_map_sum {ι α : Type*} (s : Finset ι) (M : List α)
    (f : ι → α → ℂ) :
    (∑ j ∈ s, (M.map (fun x => f j x)).sum) =
      (M.map (fun x => ∑ j ∈ s, f j x)).sum := by
  induction M with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

structure BoundedPiece (a : ℕ) (inner : Set ℂ) (room : Set (ComplexSpace a)) where
  coeff : (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ
  analytic : ∀ κ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => coeff κ p.1 p.2) (inner ×ˢ room)

def BoundedPiece.zero {a : ℕ} {inner : Set ℂ} {room : Set (ComplexSpace a)} :
    BoundedPiece a inner room where
  coeff _ _ _ := 0
  analytic _ := analyticOnNhd_const

def BoundedPiece.add {a : ℕ} {inner : Set ℂ} {room : Set (ComplexSpace a)}
    (P₁ P₂ : BoundedPiece a inner room) : BoundedPiece a inner room where
  coeff κ q w := P₁.coeff κ q w + P₂.coeff κ q w
  analytic κ := (P₁.analytic κ).add (P₂.analytic κ)

def BoundedPiece.listSum {a : ℕ} {inner : Set ℂ} {room : Set (ComplexSpace a)} :
    List (BoundedPiece a inner room) → BoundedPiece a inner room
  | [] => BoundedPiece.zero
  | P :: rest => BoundedPiece.add P (BoundedPiece.listSum rest)

lemma BoundedPiece.listSum_coeff {a : ℕ} {inner : Set ℂ} {room : Set (ComplexSpace a)}
    (L : List (BoundedPiece a inner room)) (κ : Fin 2 → ℕ) (q : ℂ) (w : ComplexSpace a) :
    (BoundedPiece.listSum L).coeff κ q w = (L.map (fun P => P.coeff κ q w)).sum := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [BoundedPiece.listSum, List.map_cons, List.sum_cons, ← ih]
    rfl

lemma doubleSum_shear_reindex (N : ℕ) (f : (Fin 2 → ℕ) → ℂ) (u₀ u₁ v : ℂ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        f ![i, j] * (if j = 0 then 0 else ((j : ℂ) * v) * (u₀ ^ (i + 1) * u₁ ^ (j - 1)))) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        (if (![i, j] : Fin 2 → ℕ) 0 = 0 then 0
          else (((![i, j] : Fin 2 → ℕ) 1 + 1 : ℕ) : ℂ) * v *
            f ![(![i, j] : Fin 2 → ℕ) 0 - 1, (![i, j] : Fin 2 → ℕ) 1 + 1]) * u₀ ^ i * u₁ ^ j := by
  rcases N with _ | M
  · simp
  · rw [Finset.sum_range_succ (f := fun i => ∑ j ∈ Finset.range (M + 1 - i),
        f ![i, j] * (if j = 0 then (0 : ℂ) else ((j : ℂ) * v) * (u₀ ^ (i + 1) * u₁ ^ (j - 1))))]
    have htop : (∑ j ∈ Finset.range (M + 1 - M),
        f ![M, j] * (if j = 0 then (0 : ℂ)
          else ((j : ℂ) * v) * (u₀ ^ (M + 1) * u₁ ^ (j - 1)))) = 0 := by
      have h1 : M + 1 - M = 1 := by omega
      rw [h1, Finset.range_one, Finset.sum_singleton]
      simp
    rw [htop, add_zero]
    rw [Finset.sum_range_succ' (f := fun b₀ => ∑ b₁ ∈ Finset.range (M + 1 - b₀),
      (if (![b₀, b₁] : Fin 2 → ℕ) 0 = 0 then (0 : ℂ)
        else (((![b₀, b₁] : Fin 2 → ℕ) 1 + 1 : ℕ) : ℂ) * v *
          f ![(![b₀, b₁] : Fin 2 → ℕ) 0 - 1, (![b₀, b₁] : Fin 2 → ℕ) 1 + 1]) * u₀ ^ b₀ * u₁ ^ b₁)]
    have hbot : (∑ b₁ ∈ Finset.range (M + 1 - 0),
        (if (![0, b₁] : Fin 2 → ℕ) 0 = 0 then (0 : ℂ)
          else (((![0, b₁] : Fin 2 → ℕ) 1 + 1 : ℕ) : ℂ) * v *
            f ![(![0, b₁] : Fin 2 → ℕ) 0 - 1, (![0, b₁] : Fin 2 → ℕ) 1 + 1]) * u₀ ^ 0 * u₁ ^ b₁) =
        0 := by
      simp
    rw [hbot, add_zero]
    refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
    have ha₀_lt : a₀ < M := Finset.mem_range.mp ha₀
    have hsub1 : M + 1 - a₀ = (M - a₀) + 1 := by omega
    have hsub2 : M + 1 - (a₀ + 1) = M - a₀ := by omega
    rw [hsub1, Finset.sum_range_succ', hsub2]
    simp only [ite_true, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    have hb0 : (![a₀ + 1, b₁] : Fin 2 → ℕ) 0 = a₀ + 1 := rfl
    have hb1 : (![a₀ + 1, b₁] : Fin 2 → ℕ) 1 = b₁ := rfl
    rw [hb0, hb1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    ring

@[irreducible] def derivBoundedEmit {a : ℕ} (d n : ℕ) {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hc : ∀ π κ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (inner ×ˢ room))
    (π : ℤ × ℕ) : List ((ℤ × ℕ) × BoundedPiece a inner' room') :=
  let hprod : inner' ×ˢ room' ⊆ inner ×ˢ room := Set.prod_mono hin hrm
  let P₁ : BoundedPiece a inner' room' :=
    { coeff := fun κ q w =>
        (n : ℂ) * (v_q - v_Q) * c π κ q w +
          fderiv ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (q, w) (v_q, v_w)
      analytic := fun κ => by
        let L : ((ℂ × ComplexSpace a) →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ (v_q, v_w)
        exact (analyticOnNhd_const.mul ((hc π κ).mono hprod)).add
          ((L.comp_analyticOnNhd (hc π κ).fderiv).mono hprod) }
  let P₂ : BoundedPiece a inner' room' :=
    { coeff := fun κ q w =>
        (((π.1 : ℂ) - ((κ 0 + κ 1 : ℕ) : ℂ)) / (d : ℂ)) * v_Q * c π κ q w +
          (if κ 0 = 0 then 0 else ((κ 1 + 1 : ℕ) : ℂ) * v_Q * c π ![κ 0 - 1, κ 1 + 1] q w)
      analytic := fun κ => by
        refine (analyticOnNhd_const.mul ((hc π κ).mono hprod)).add ?_
        split_ifs
        · exact analyticOnNhd_const
        · exact analyticOnNhd_const.mul ((hc π ![κ 0 - 1, κ 1 + 1]).mono hprod) }
  let P₃ : BoundedPiece a inner' room' :=
    { coeff := fun κ q w => ((π.2 : ℂ) * v_Q) * c π κ q w
      analytic := fun κ => analyticOnNhd_const.mul ((hc π κ).mono hprod) }
  [(π, P₁), ((π.1 - d, π.2), P₂), ((π.1 - d, π.2 - 1), P₃)]

def derivBoundedPrefactors {a : ℕ} (d n : ℕ) {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hc : ∀ π κ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (inner ×ˢ room)) :
    Finset (ℤ × ℕ) :=
  (((S.toList.flatMap (derivBoundedEmit d n hin hrm v_q v_Q v_w c hc)).map Prod.fst)).toFinset

def derivBoundedPiece {a : ℕ} (d n : ℕ) {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hc : ∀ π κ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (inner ×ˢ room))
    (π' : ℤ × ℕ) : BoundedPiece a inner' room' :=
  BoundedPiece.listSum
    (filterSnd (S.toList.flatMap (derivBoundedEmit d n hin hrm v_q v_Q v_w c hc)) π')

lemma derivBoundedEmit_sum_eq {a d : ℕ} (hd : 0 < d) (n N : ℕ)
    {inner inner' : Set ℂ} {room room' : Set (ComplexSpace a)}
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hc : ∀ π κ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (inner ×ˢ room))
    (π : ℤ × ℕ) {q Q : ℂ} (hQ_ne : Q ≠ 0) (w : ComplexSpace a) (u₀ u₁ : ℂ) :
    (n : ℂ) * (v_q - v_Q) *
        (chargeBoundedPrefactor d π Q *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
            c π ![i, j] q w * u₀ ^ i * u₁ ^ j) +
      (((π.1 : ℂ) / (d : ℂ) * v_Q * chargeBoundedPrefactor d (π.1 - d, π.2) Q +
          (π.2 : ℂ) * v_Q * chargeBoundedPrefactor d (π.1 - d, π.2 - 1) Q) *
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
          c π ![i, j] q w * u₀ ^ i * u₁ ^ j +
        chargeBoundedPrefactor d π Q *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
            (fderiv ℂ (fun p : ℂ × ComplexSpace a => c π ![i, j] p.1 p.2) (q, w) (v_q, v_w) *
                (u₀ ^ i * u₁ ^ j) +
              c π ![i, j] q w *
                (((-((i + j : ℕ) : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ * (u₀ ^ i * u₁ ^ j) +
                  if j = 0 then 0
                  else ((j : ℂ) * v_Q) * Q⁻¹ * (u₀ ^ (i + 1) * u₁ ^ (j - 1))))) =
      (((derivBoundedEmit d n hin hrm v_q v_Q v_w c hc π).map (fun e =>
        chargeBoundedPrefactor d e.1 Q *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
            e.2.coeff ![i, j] q w * u₀ ^ i * u₁ ^ j)).sum) := by
  unfold derivBoundedEmit
  dsimp only
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hshear := doubleSum_shear_reindex N (fun κ => c π κ q w) u₀ u₁ v_Q
  have hsplit_inner :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        (fderiv ℂ (fun p : ℂ × ComplexSpace a => c π ![i, j] p.1 p.2) (q, w) (v_q, v_w) *
            (u₀ ^ i * u₁ ^ j) +
          c π ![i, j] q w *
            (((-((i + j : ℕ) : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ * (u₀ ^ i * u₁ ^ j) +
              if j = 0 then 0
              else ((j : ℂ) * v_Q) * Q⁻¹ * (u₀ ^ (i + 1) * u₁ ^ (j - 1))))) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        fderiv ℂ (fun p : ℂ × ComplexSpace a => c π ![i, j] p.1 p.2) (q, w) (v_q, v_w) *
          u₀ ^ i * u₁ ^ j) +
      Q⁻¹ * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        (((-((i + j : ℕ) : ℂ) / (d : ℂ)) * v_Q) * c π ![i, j] q w) * u₀ ^ i * u₁ ^ j) +
      Q⁻¹ * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        c π ![i, j] q w *
          (if j = 0 then 0 else ((j : ℂ) * v_Q) * (u₀ ^ (i + 1) * u₁ ^ (j - 1)))) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit_inner, hshear]
  have hQinv_pref : chargeBoundedPrefactor d π Q * Q⁻¹ =
      chargeBoundedPrefactor d (π.1 - d, π.2) Q :=
    chargeBoundedPrefactor_mul_inv_Q hd π hQ_ne
  have hmul_Qinv : ∀ X Y Z : ℂ,
      chargeBoundedPrefactor d π Q * (X + Q⁻¹ * Y + Q⁻¹ * Z) =
        chargeBoundedPrefactor d π Q * X +
          chargeBoundedPrefactor d (π.1 - d, π.2) Q * Y +
          chargeBoundedPrefactor d (π.1 - d, π.2) Q * Z := by
    intro X Y Z
    calc chargeBoundedPrefactor d π Q * (X + Q⁻¹ * Y + Q⁻¹ * Z)
        = chargeBoundedPrefactor d π Q * X +
            (chargeBoundedPrefactor d π Q * Q⁻¹) * Y +
            (chargeBoundedPrefactor d π Q * Q⁻¹) * Z := by ring
      _ = chargeBoundedPrefactor d π Q * X +
            chargeBoundedPrefactor d (π.1 - d, π.2) Q * Y +
            chargeBoundedPrefactor d (π.1 - d, π.2) Q * Z := by rw [hQinv_pref]
  rw [hmul_Qinv]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi0 : (![i, j] : Fin 2 → ℕ) 0 = i := rfl
  have hj1 : (![i, j] : Fin 2 → ℕ) 1 = j := rfl
  rw [hi0, hj1]
  ring

lemma hasDerivAt_chargeBoundedSummand_exp_slice {a d : ℕ} (hd : 0 < d) (n N : ℕ)
    {inner inner' : Set ℂ} {room room' : Set (ComplexSpace a)}
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hc : ∀ π κ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (inner ×ˢ room))
    (π : ℤ × ℕ) {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hQ : Q ∈ Complex.slitPlane) (hw : w ∈ room') :
    HasDerivAt
      (fun t : ℂ =>
        Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          (chargeBoundedPrefactor d π (Q + t * v_Q) *
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
              c π ![i, j] (q + t * v_q) (w + t • v_w) *
                chargePower d (-1) (Q + t * v_Q) ^ i *
                (chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q)) ^ j))
      (((derivBoundedEmit d n hin hrm v_q v_Q v_w c hc π).map (fun e =>
        chargeBoundedPrefactor d e.1 Q *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
            e.2.coeff ![i, j] q w *
              chargePower d (-1) Q ^ i *
              (chargePower d (-1) Q * Complex.log Q) ^ j)).sum) 0 := by
  have hQ_ne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ
  have hq_in : q ∈ inner := hin hq
  have hw_rm : w ∈ room := hrm hw
  have he_t : HasDerivAt (fun t : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * t))
      ((n : ℂ) * (v_q - v_Q)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((n : ℂ) * (v_q - v_Q))).cexp
  have hpref := hasDerivAt_chargeBoundedPrefactor_slice hd π hQ v_Q
  have hsum_ij : HasDerivAt
      (fun t : ℂ => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        c π ![i, j] (q + t * v_q) (w + t • v_w) *
          (chargePower d (-1) (Q + t * v_Q) ^ i *
            (chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q)) ^ j))
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        (fderiv ℂ (fun p : ℂ × ComplexSpace a => c π ![i, j] p.1 p.2) (q, w) (v_q, v_w) *
            (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j) +
          c π ![i, j] q w *
            (((-((i + j : ℕ) : ℂ) / (d : ℂ)) * v_Q) * Q⁻¹ *
                (chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j) +
              if j = 0 then 0
              else ((j : ℂ) * v_Q) * Q⁻¹ *
                (chargePower d (-1) Q ^ (i + 1) *
                  (chargePower d (-1) Q * Complex.log Q) ^ (j - 1))))) 0 := by
    refine hasDerivAt_finset_sum _ _ _ 0 fun i _ => ?_
    refine hasDerivAt_finset_sum _ _ _ 0 fun j _ => ?_
    have hd_c : DifferentiableAt ℂ
        (fun p : ℂ × ComplexSpace a => c π ![i, j] p.1 p.2) (q, w) :=
      (hc π ![i, j] (q, w) ⟨hq_in, hw_rm⟩).differentiableAt
    have hlin : HasDerivAt (fun t : ℂ => (q + t * v_q, w + t • v_w)) (v_q, v_w) 0 :=
      hasDerivAt_prodMk (by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v_q).const_add q)
        (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v_w).const_add w)
    have hp0 : (q, w) = (q + (0 : ℂ) * v_q, w + (0 : ℂ) • v_w) := by simp
    have hc_hd : HasDerivAt (fun t : ℂ => c π ![i, j] (q + t * v_q) (w + t • v_w))
        (fderiv ℂ (fun p : ℂ × ComplexSpace a => c π ![i, j] p.1 p.2) (q, w) (v_q, v_w)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hd_c.hasFDerivAt hlin hp0
    have hm_hd := hasDerivAt_boundedMonomial_slice hd hQ v_Q i j
    refine (hc_hd.mul hm_hd).congr_deriv ?_
    simp only [zero_mul, zero_smul, add_zero]
  have hfun_ij :
      (fun t : ℂ => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        c π ![i, j] (q + t * v_q) (w + t • v_w) *
          (chargePower d (-1) (Q + t * v_Q) ^ i *
            (chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q)) ^ j)) =
      (fun t : ℂ => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        c π ![i, j] (q + t * v_q) (w + t • v_w) *
          chargePower d (-1) (Q + t * v_Q) ^ i *
          (chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q)) ^ j) := by
    funext t; simp_rw [mul_assoc]
  rw [hfun_ij] at hsum_ij
  have hprod_hd := he_t.mul (hpref.mul hsum_ij)
  refine hprod_hd.congr_deriv ?_
  simp only [Pi.mul_apply, mul_zero, Complex.exp_zero, one_mul, zero_mul, zero_smul, add_zero]
  exact derivBoundedEmit_sum_eq hd n N hin hrm v_q v_Q v_w c hc π hQ_ne w
    (chargePower d (-1) Q) (chargePower d (-1) Q * Complex.log Q)

lemma hasDerivAt_chargeBoundedTerm_exp_slice {a : ℕ} {d : ℕ} (hd : 0 < d) (n N : ℕ)
    {inner inner' : Set ℂ} {room room' : Set (ComplexSpace a)}
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hc : ∀ π κ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => c π κ p.1 p.2) (inner ×ˢ room))
    {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hQ : Q ∈ Complex.slitPlane) (hw : w ∈ room') :
    HasDerivAt
      (fun t : ℂ =>
        Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeBoundedTerm d N S c (q + t * v_q) (Q + t * v_Q) (w + t • v_w))
      (chargeBoundedTerm d N
        (derivBoundedPrefactors d n hin hrm v_q v_Q v_w S c hc)
        (fun π' => (derivBoundedPiece d n hin hrm v_q v_Q v_w S c hc π').coeff)
        q Q w) 0 := by
  have hsum_all := hasDerivAt_finset_sum S _ _ 0
    (fun π _ => hasDerivAt_chargeBoundedSummand_exp_slice hd n N hin hrm
      v_q v_Q v_w c hc π hq hQ hw)
  have hfun_eq :
      (fun t : ℂ => ∑ π ∈ S, Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
        (chargeBoundedPrefactor d π (Q + t * v_Q) *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
            c π ![i, j] (q + t * v_q) (w + t • v_w) *
              chargePower d (-1) (Q + t * v_Q) ^ i *
              (chargePower d (-1) (Q + t * v_Q) * Complex.log (Q + t * v_Q)) ^ j)) =
      (fun t : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
        chargeBoundedTerm d N S c (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) := by
    funext t
    unfold chargeBoundedTerm
    rw [Finset.mul_sum]
  rw [hfun_eq] at hsum_all
  refine hsum_all.congr_deriv ?_
  unfold chargeBoundedTerm derivBoundedPrefactors derivBoundedPiece
  rw [← sum_filterSnd_flatMap S (derivBoundedEmit d n hin hrm v_q v_Q v_w c hc)
    (fun π' => chargeBoundedPrefactor d π' Q)
    (fun P => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
      P.coeff ![i, j] q w *
        chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j)]
  refine Finset.sum_congr rfl fun π' _ => ?_
  congr 1
  let M := filterSnd (S.toList.flatMap (derivBoundedEmit d n hin hrm v_q v_Q v_w c hc)) π'
  change _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
    (BoundedPiece.listSum M).coeff ![i, j] q w *
      chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j
  have hswap :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        (BoundedPiece.listSum M).coeff ![i, j] q w *
          chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j) =
      (M.map (fun P => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        P.coeff ![i, j] q w *
          chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j)).sum := by
    simp_rw [BoundedPiece.listSum_coeff, list_sum_mul_const, finset_sum_list_map_sum]
  exact hswap.symm

lemma subset_of_ball_subset {E : Type*} [PseudoMetricSpace E] {s t : Set E} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ x ∈ s, Metric.ball x δ ⊆ t) : s ⊆ t :=
  fun x hx => h x hx (Metric.mem_ball_self hδ)

@[irreducible] def derivFringeEmit {a : ℕ} (d n : ℕ) {radius radius' : ℝ}
    {inner inner' : Set ℂ} {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (basePiece : ℤ × ℤ × ℕ × ℕ → KernelPiece a radius inner room spread)
    (π : ℤ × ℤ × ℕ × ℕ) :
    List ((ℤ × ℤ × ℕ × ℕ) × KernelPiece a radius' inner' room' spread') :=
  let P := basePiece π
  let P_mono := KernelPiece.mono hr' hr_lt.le
    (subset_of_ball_subset hδ_in hin_ball) (subset_of_ball_subset hδ_w hroom)
    hsp' hsp_lt.le P
  let P_in := KernelPiece.mono hr' hr_lt.le Subset.rfl
    (subset_of_ball_subset hδ_w hroom) (hsp'.trans hsp_lt) (le_refl spread) P
  let P_w := KernelPiece.mono hr' hr_lt.le
    (subset_of_ball_subset hδ_in hin_ball) Subset.rfl hsp' hsp_lt.le P
  let P_rad := KernelPiece.mono (hr'.trans hr_lt) (le_refl radius)
    (subset_of_ball_subset hδ_in hin_ball) (subset_of_ball_subset hδ_w hroom)
    hsp' hsp_lt.le P
  [ (π, KernelPiece.scale hsp' ((n : ℂ) * (v_q - v_Q)) 0 P_mono),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      KernelPiece.scale hsp' (((π.1 : ℂ) / (d : ℂ)) * v_q) 0 P_mono),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      KernelPiece.scale hsp' (((π.2.1 : ℂ) / (d : ℂ)) * v_Q) (-v_Q) P_mono),
    ((π.1 - d, π.2.1, π.2.2.1 - 1, π.2.2.2),
      KernelPiece.scale hsp' ((π.2.2.1 : ℂ) * v_q) 0 P_mono),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2 - 1),
      KernelPiece.scale hsp' ((π.2.2.2 : ℂ) * v_Q) 0 P_mono),
    (π, KernelPiece.derivInner hr' hsp' hsp_lt hδ_in hin_ball hin_gt v_q P_in),
    (π, KernelPiece.derivW hr' hsp' hδ_w hroom v_w P_w),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      KernelPiece.profileEuler hr' hr_lt hsp' 0 (v_q / (d : ℂ)) P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      KernelPiece.profileEuler hr' hr_lt hsp' 0 (-v_Q / (d : ℂ)) P_rad),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      KernelPiece.profileEuler hr' hr_lt hsp' 1 (v_q / (d : ℂ)) P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      KernelPiece.profileEuler hr' hr_lt hsp' 1 (-v_Q / (d : ℂ)) P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      KernelPiece.profileShear hr' hr_lt hsp' v_Q P_rad),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      KernelPiece.profileShear hr' hr_lt hsp' (-v_q) P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      KernelPiece.derivTailLinear hr' hr_lt hsp' 0 0 (-v_Q / (d : ℂ)) P_rad),
    ((π.1, π.2.1 - d - 1, π.2.2.1, π.2.2.2),
      KernelPiece.derivTailLinear hr' hr_lt hsp' 0 v_Q 0 P_rad),
    ((π.1, π.2.1 - d, π.2.2.1, π.2.2.2),
      KernelPiece.derivTailLinear hr' hr_lt hsp' 1 0 (-v_Q / (d : ℂ)) P_rad),
    ((π.1 - d, π.2.1 - 1, π.2.2.1, π.2.2.2),
      KernelPiece.derivTailLinear hr' hr_lt hsp' 1 v_q 0 P_rad),
    ((π.1 - d, π.2.1, π.2.2.1, π.2.2.2),
      KernelPiece.derivTailLinear hr' hr_lt hsp' 2 0 (-v_q / (d : ℂ)) P_rad),
    ((π.1 - d - 1, π.2.1, π.2.2.1, π.2.2.2),
      KernelPiece.derivTailLinear hr' hr_lt hsp' 2 v_q 0 P_rad) ]

def derivPrefactors {a : ℕ} (d n : ℕ) {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℤ × ℤ × ℕ × ℕ → KernelPiece a radius inner room spread) :
    Finset (ℤ × ℤ × ℕ × ℕ) :=
  (((S.toList.flatMap
    (derivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
      v_q v_Q v_w basePiece)).map Prod.fst)).toFinset

def derivKernelPiece {a : ℕ} (d n : ℕ) {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℤ × ℤ × ℕ × ℕ → KernelPiece a radius inner room spread)
    (π' : ℤ × ℤ × ℕ × ℕ) :
    KernelPiece a radius' inner' room' spread' :=
  KernelPiece.listSum hr' hsp'
    (filterSnd
      (S.toList.flatMap
        (derivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
          v_q v_Q v_w basePiece))
      π')

lemma KernelPiece.mono_fringe {a : ℕ} {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' : ℝ}
    (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    (hin : inner' ⊆ inner) (hrm : room' ⊆ room)
    (hsp' : 0 < spread') (hsp_le : spread' ≤ spread)
    (P : KernelPiece a radius inner room spread) :
    (KernelPiece.mono hr' hr_le hin hrm hsp' hsp_le P).fringe = P.fringe := rfl

lemma KernelPiece.scale_fringe {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ} (hsp : 0 < spread) (c₀ c₁ : ℂ)
    (P : KernelPiece a radius inner room spread)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (KernelPiece.scale hsp c₀ c₁ P).fringe j R q ζ w =
      (c₀ + c₁ * (j : ℂ)) * P.fringe j R q ζ w := rfl

lemma KernelPiece.derivInner_fringe {a : ℕ} {radius : ℝ} {inner inner' : Set ℂ}
    {room : Set (ComplexSpace a)} {spread spread' δ_in : ℝ}
    (hr : 0 < radius) (hsp' : 0 < spread') (hsp_lt : spread' < spread) (hδ_in : 0 < δ_in)
    (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (v_q : ℂ) (P : KernelPiece a radius inner room spread)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (KernelPiece.derivInner hr hsp' hsp_lt hδ_in hin_ball hin_gt v_q P).fringe j R q ζ w =
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (v_q, 0, 0) := rfl

lemma KernelPiece.derivW_fringe {a : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread δ_w : ℝ}
    (hr : 0 < radius) (hsp : 0 < spread) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : KernelPiece a radius inner room spread)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (KernelPiece.derivW hr hsp hδ_w hroom v_w P).fringe j R q ζ w =
      fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) (0, 0, v_w) := rfl

lemma KernelPiece.profileEuler_fringe {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (b : Fin 2) (c : ℂ) (P : KernelPiece a radius inner room spread)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (KernelPiece.profileEuler hr' hr_lt hsp b c P).fringe j R q ζ w =
      c * ζ (headIdx b) *
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single (headIdx b) 1, 0) := rfl

lemma KernelPiece.profileShear_fringe {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (c : ℂ) (P : KernelPiece a radius inner room spread)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (KernelPiece.profileShear hr' hr_lt hsp c P).fringe j R q ζ w =
      c * ζ 0 *
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single 1 1, 0) := rfl

lemma KernelPiece.derivTailLinear_fringe {a : ℕ} {radius radius' : ℝ} {inner : Set ℂ}
    {room : Set (ComplexSpace a)} {spread : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius) (hsp : 0 < spread)
    (m : Fin 3) (c₀ c₁ : ℂ) (P : KernelPiece a radius inner room spread)
    (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    (KernelPiece.derivTailLinear hr' hr_lt hsp m c₀ c₁ P).fringe j R q ζ w =
      (c₀ + c₁ * ζ (tailIdx m)) *
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, Pi.single (tailIdx m) 1, 0) := rfl

lemma derivFringeEmit_sum_eq {a d : ℕ} (hd : 0 < d) (n J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (basePiece : ℤ × ℤ × ℕ × ℕ → KernelPiece a radius inner room spread)
    (π : ℤ × ℤ × ℕ × ℕ) (R : ℝ) {q Q : ℂ} (hq_ne : q ≠ 0) (hQ_ne : Q ≠ 0)
    (w : ComplexSpace a) :
    let ζ := chargeArguments d q Q
    let dζ := chargeArgumentsDeriv d q Q v_q v_Q
    (n : ℂ) * (v_q - v_Q) *
        (chargePrefactor d π q Q *
          ∑ j ∈ Finset.range J, (basePiece π).fringe j R q ζ w * Q⁻¹ ^ j) +
      ((((π.1 : ℂ) / (d : ℂ) * v_q * chargePrefactor d (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q Q +
          (π.2.1 : ℂ) / (d : ℂ) * v_Q * chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q Q +
          (π.2.2.1 : ℂ) * v_q * chargePrefactor d (π.1 - d, π.2.1, π.2.2.1 - 1, π.2.2.2) q Q +
          (π.2.2.2 : ℂ) * v_Q * chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2 - 1) q Q) *
        ∑ j ∈ Finset.range J, (basePiece π).fringe j R q ζ w * Q⁻¹ ^ j) +
      chargePrefactor d π q Q *
        ∑ j ∈ Finset.range J,
          ((fderiv ℂ
                (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                  (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                (q, ζ, w) (v_q, 0, 0) +
              (∑ i : Fin 5, dζ i *
                fderiv ℂ
                  (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                    (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                  (q, ζ, w) (0, Pi.single i 1, 0)) +
              fderiv ℂ
                (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                  (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                (q, ζ, w) (0, 0, v_w)) * Q⁻¹ ^ j +
            (basePiece π).fringe j R q ζ w * (-(j : ℂ) * v_Q * Q⁻¹ ^ (j + 1)))) =
      (((derivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
          v_q v_Q v_w basePiece π).map (fun e =>
        chargePrefactor d e.1 q Q *
          ∑ j ∈ Finset.range J, e.2.fringe j R q ζ w * Q⁻¹ ^ j)).sum) := by
  intro ζ dζ
  unfold derivFringeEmit
  dsimp only
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  dsimp only [KernelPiece.scale_fringe, KernelPiece.derivInner_fringe, KernelPiece.derivW_fringe,
    KernelPiece.profileEuler_fringe, KernelPiece.profileShear_fringe,
    KernelPiece.derivTailLinear_fringe, KernelPiece.mono_fringe]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_five]
  have hdζ0 : dζ 0 = (v_q / (d : ℂ)) * q⁻¹ * ζ 0 + (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 0 := rfl
  have hdζ1 : dζ 1 = (v_q / (d : ℂ)) * q⁻¹ * ζ 1 + (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 1 +
      v_Q * Q⁻¹ * ζ 0 + (-v_q) * q⁻¹ * ζ 0 := rfl
  have hdζ2 : dζ 2 = (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 2 + v_Q * Q⁻¹ * chargePower d (-1) Q := rfl
  have hdζ3 : dζ 3 = (-v_Q / (d : ℂ)) * Q⁻¹ * ζ 3 + v_q * q⁻¹ * chargePower d (-1) Q := rfl
  have hdζ4 : dζ 4 = (-v_q / (d : ℂ)) * q⁻¹ * ζ 4 + v_q * q⁻¹ * chargePower d (-1) q := rfl
  have hh0 : headIdx 0 = (0 : Fin 5) := rfl
  have hh1 : headIdx 1 = (1 : Fin 5) := rfl
  have ht0 : tailIdx 0 = (2 : Fin 5) := rfl
  have ht1 : tailIdx 1 = (3 : Fin 5) := rfl
  have ht2 : tailIdx 2 = (4 : Fin 5) := rfl
  have hp_q : chargePrefactor d (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * q⁻¹ := (chargePrefactor_mul_inv_q hd π hq_ne Q).symm
  have hp_Q : chargePrefactor d (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * Q⁻¹ := (chargePrefactor_mul_inv_Q hd π q hQ_ne).symm
  have hp_QQ : chargePrefactor d (π.1, π.2.1 - d - 1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * Q⁻¹ * chargePower d (-1) Q := by
    rw [← chargePrefactor_mul_Q_neg_one hd (π.1, π.2.1 - d, π.2.2.1, π.2.2.2) q hQ_ne, hp_Q]
  have hp_qQ : chargePrefactor d (π.1 - d, π.2.1 - 1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * q⁻¹ * chargePower d (-1) Q := by
    rw [← chargePrefactor_mul_Q_neg_one hd (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) q hQ_ne, hp_q]
  have hp_qq : chargePrefactor d (π.1 - d - 1, π.2.1, π.2.2.1, π.2.2.2) q Q =
      chargePrefactor d π q Q * q⁻¹ * chargePower d (-1) q := by
    rw [← chargePrefactor_mul_q_neg_one hd (π.1 - d, π.2.1, π.2.2.1, π.2.2.2) hq_ne Q, hp_q]
  rw [hdζ0, hdζ1, hdζ2, hdζ3, hdζ4, hh0, hh1, ht0, ht1, ht2,
    hp_QQ, hp_qQ, hp_qq, hp_q, hp_Q, pow_succ]
  ring

lemma hasDerivAt_chargeFringeSummand_exp_slice {a d : ℕ} (hd : 0 < d) (n J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (basePiece : ℤ × ℤ × ℕ × ℕ → KernelPiece a radius inner room spread)
    (π : ℤ × ℤ × ℕ × ℕ)
    {R : ℝ} {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hqR : ‖q‖ < spread * R)
    (hq_slit : q ∈ Complex.slitPlane) (hQ_slit : Q ∈ Complex.slitPlane)
    (hζ : chargeArguments d q Q ∈ Metric.ball 0 radius) (hw : w ∈ room') :
    HasDerivAt
      (fun t : ℂ =>
        Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          (chargePrefactor d π (q + t * v_q) (Q + t * v_Q) *
            ∑ j ∈ Finset.range J,
              (basePiece π).fringe j R (q + t * v_q)
                (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w) *
                (Q + t * v_Q)⁻¹ ^ j))
      (((derivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
          v_q v_Q v_w basePiece π).map (fun e =>
        chargePrefactor d e.1 q Q *
          ∑ j ∈ Finset.range J,
            e.2.fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j)).sum) 0 := by
  have hq_ne : q ≠ 0 := Complex.slitPlane_ne_zero hq_slit
  have hQ_ne : Q ≠ 0 := Complex.slitPlane_ne_zero hQ_slit
  have hq_in : q ∈ inner := hin_ball q hq (Metric.mem_ball_self hδ_in)
  have hw_rm : w ∈ room := hroom w hw (Metric.mem_ball_self hδ_w)
  let ζ := chargeArguments d q Q
  let dζ := chargeArgumentsDeriv d q Q v_q v_Q
  have he_t : HasDerivAt (fun t : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * t))
      ((n : ℂ) * (v_q - v_Q)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((n : ℂ) * (v_q - v_Q))).cexp
  have hpref := hasDerivAt_chargePrefactor_slice hd π hq_slit hQ_slit v_q v_Q
  have hsum_j : HasDerivAt
      (fun t : ℂ => ∑ j ∈ Finset.range J,
        (basePiece π).fringe j R (q + t * v_q)
          (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w) *
          (Q + t * v_Q)⁻¹ ^ j)
      (∑ j ∈ Finset.range J,
        ((fderiv ℂ
              (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                (basePiece π).fringe j R p.1 p.2.1 p.2.2)
              (q, ζ, w) (v_q, 0, 0) +
            (∑ i : Fin 5, dζ i *
              fderiv ℂ
                (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                  (basePiece π).fringe j R p.1 p.2.1 p.2.2)
                (q, ζ, w) (0, Pi.single i 1, 0)) +
            fderiv ℂ
              (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                (basePiece π).fringe j R p.1 p.2.1 p.2.2)
              (q, ζ, w) (0, 0, v_w)) * Q⁻¹ ^ j +
          (basePiece π).fringe j R q ζ w * (-(j : ℂ) * v_Q * Q⁻¹ ^ (j + 1)))) 0 := by
    refine hasDerivAt_finset_sum _ _ _ 0 fun j _ => ?_
    have hd_fr : DifferentiableAt ℂ
        (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => (basePiece π).fringe j R p.1 p.2.1 p.2.2)
        (q, ζ, w) :=
      ((basePiece π).fringe_analytic j R (q, ζ, w) ⟨hq_in, hqR, hζ, hw_rm⟩).differentiableAt
    have hcomp : HasDerivAt
        (fun t : ℂ => (basePiece π).fringe j R (q + t * v_q)
          (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w))
        (fderiv ℂ
            (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              (basePiece π).fringe j R p.1 p.2.1 p.2.2)
            (q, ζ, w) (v_q, 0, 0) +
          (∑ i : Fin 5, dζ i *
            fderiv ℂ
              (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
                (basePiece π).fringe j R p.1 p.2.1 p.2.2)
              (q, ζ, w) (0, Pi.single i 1, 0)) +
          fderiv ℂ
            (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              (basePiece π).fringe j R p.1 p.2.1 p.2.2)
            (q, ζ, w) (0, 0, v_w)) 0 :=
      hasDerivAt_fringe_comp
        (G := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
          (basePiece π).fringe j R p.1 p.2.1 p.2.2)
        (q_c := fun t => q + t * v_q)
        (ζ_c := fun t => chargeArguments d (q + t * v_q) (Q + t * v_Q))
        (dζ := dζ)
        hd_fr (by simp)
        (by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v_q).const_add q)
        (by simp [ζ])
        (fun i => hasDerivAt_chargeArguments_slice hd hq_slit hQ_slit v_q v_Q i) v_w
    have hinv := hasDerivAt_inv_pow_slice hQ_ne v_Q j
    refine (hcomp.mul hinv).congr_deriv ?_
    simp only [zero_mul, zero_smul, add_zero]
    rfl
  have hprod_hd := he_t.mul (hpref.mul hsum_j)
  refine hprod_hd.congr_deriv ?_
  simp only [Pi.mul_apply, mul_zero, Complex.exp_zero, one_mul, zero_mul, zero_smul, add_zero]
  exact derivFringeEmit_sum_eq hd n J hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
    v_q v_Q v_w basePiece π R hq_ne hQ_ne w

lemma hasDerivAt_chargeFringeTerm_exp_slice {a d : ℕ} (hd : 0 < d) (n J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℤ × ℤ × ℕ × ℕ → KernelPiece a radius inner room spread)
    {R : ℝ} {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hqR : ‖q‖ < spread * R)
    (hq_slit : q ∈ Complex.slitPlane) (hQ_slit : Q ∈ Complex.slitPlane)
    (hζ : chargeArguments d q Q ∈ Metric.ball 0 radius) (hw : w ∈ room') :
    HasDerivAt
      (fun t : ℂ =>
        Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeFringeTerm d S (fun π => (basePiece π).fringe) J R
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w))
      (chargeFringeTerm d
        (derivPrefactors d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
          v_q v_Q v_w S basePiece)
        (fun π' => (derivKernelPiece d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
          v_q v_Q v_w S basePiece π').fringe)
        J R q Q w) 0 := by
  have hsum_all := hasDerivAt_finset_sum S _ _ 0
    (fun π _ => hasDerivAt_chargeFringeSummand_exp_slice hd n J hr' hr_lt hsp' hsp_lt
      hδ_in hin_ball hin_gt hδ_w hroom v_q v_Q v_w basePiece π hq hqR hq_slit hQ_slit hζ hw)
  have hfun_eq :
      (fun t : ℂ => ∑ π ∈ S, Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
        (chargePrefactor d π (q + t * v_q) (Q + t * v_Q) *
          ∑ j ∈ Finset.range J,
            (basePiece π).fringe j R (q + t * v_q)
              (chargeArguments d (q + t * v_q) (Q + t * v_Q)) (w + t • v_w) *
              (Q + t * v_Q)⁻¹ ^ j)) =
      (fun t : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
        chargeFringeTerm d S (fun π => (basePiece π).fringe) J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) := by
    funext t
    unfold chargeFringeTerm
    rw [Finset.mul_sum]
  rw [hfun_eq] at hsum_all
  refine hsum_all.congr_deriv ?_
  unfold chargeFringeTerm derivPrefactors derivKernelPiece
  rw [← sum_filterSnd_flatMap S
    (derivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
      v_q v_Q v_w basePiece)
    (fun π' => chargePrefactor d π' q Q)
    (fun P => ∑ j ∈ Finset.range J, P.fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j)]
  refine Finset.sum_congr rfl fun π' _ => ?_
  congr 1
  let M := filterSnd (S.toList.flatMap
    (derivFringeEmit d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
      v_q v_Q v_w basePiece)) π'
  have hswap :
      (∑ j ∈ Finset.range J,
        (KernelPiece.listSum hr' hsp' M).fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j) =
      (M.map (fun P => ∑ j ∈ Finset.range J,
        P.fringe j R q (chargeArguments d q Q) w * Q⁻¹ ^ j)).sum := by
    simp_rw [KernelPiece.listSum_fringe, list_sum_mul_const, finset_sum_list_map_sum]
  exact hswap.symm

lemma hasDerivAt_chargeFringeSum_slice {a d : ℕ} (hd : 0 < d) (K J : ℕ)
    {radius radius' : ℝ} {inner inner' : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread spread' δ_in δ_w : ℝ}
    (hr' : 0 < radius') (hr_lt : radius' < radius)
    (hsp' : 0 < spread') (hsp_lt : spread' < spread)
    (hδ_in : 0 < δ_in) (hin_ball : ∀ q ∈ inner', Metric.ball q δ_in ⊆ inner)
    (hin_gt : ∀ q ∈ inner', 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (S : ℕ → Finset (ℤ × ℤ × ℕ × ℕ))
    (basePiece : ℕ → ℤ × ℤ × ℕ × ℕ → KernelPiece a radius inner room spread)
    {R : ℝ} {q Q : ℂ} {w : ComplexSpace a}
    (hq : q ∈ inner') (hqR : ‖q‖ < spread * R)
    (hq_slit : q ∈ Complex.slitPlane) (hQ_slit : Q ∈ Complex.slitPlane)
    (hζ : chargeArguments d q Q ∈ Metric.ball 0 radius) (hw : w ∈ room') :
    HasDerivAt
      (fun t : ℂ =>
        chargeFringeSum d S (fun n π => (basePiece n π).fringe) K J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w))
      (chargeFringeSum d
        (fun n => derivPrefactors d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
          v_q v_Q v_w (S n) (basePiece n))
        (fun n π' => (derivKernelPiece d n hr' hr_lt hsp' hsp_lt hδ_in hin_ball hin_gt hδ_w hroom
          v_q v_Q v_w (S n) (basePiece n) π').fringe)
        K J R q Q w) 0 := by
  unfold chargeFringeSum
  refine hasDerivAt_finset_sum _ _ _ 0 fun n _ => ?_
  have hterm := hasDerivAt_chargeFringeTerm_exp_slice hd n J hr' hr_lt hsp' hsp_lt
    hδ_in hin_ball hin_gt hδ_w hroom v_q v_Q v_w (S n) (basePiece n)
    hq hqR hq_slit hQ_slit hζ hw
  have hmul := hterm.const_mul (Complex.exp (-(n : ℂ) * (Q - q)))
  have hfun_eq :
      (fun t : ℂ => Complex.exp (-(n : ℂ) * (Q - q)) *
        (Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeFringeTerm d (S n) (fun π => (basePiece n π).fringe) J R
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w))) =
      (fun t : ℂ => Complex.exp (-(n : ℂ) * ((Q + t * v_Q) - (q + t * v_q))) *
        chargeFringeTerm d (S n) (fun π => (basePiece n π).fringe) J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    ring
  rwa [hfun_eq] at hmul

structure PerturbedClockMem {a : ℕ} (d : ℕ) (radius : ℝ)
    (κ θ s α : ℝ) (room U₀ : Set (ComplexSpace a)) (spread : ℝ)
    (V : Bool → Set (ℂ × ℂ)) (upper : Bool) (R : ℝ)
    (q Q v_q v_Q : ℂ) (w v_w : ComplexSpace a) (t : ℂ) : Prop where
  clock_mem : (q + t * v_q, Q + t * v_Q) ∈ ratioClockRoom κ θ s α upper
  inner_mem : q + t * v_q ∈ additiveInnerRoom θ α upper
  q_slit : q + t * v_q ∈ Complex.slitPlane
  Q_slit : Q + t * v_Q ∈ Complex.slitPlane
  V_mem : (q + t * v_q, Q + t * v_Q) ∈ V upper
  arg_mem : chargeArguments d (q + t * v_q) (Q + t * v_Q) ∈ Metric.ball 0 radius
  room_mem : w + t • v_w ∈ room
  U₀_mem : w + t • v_w ∈ U₀
  q_spread : ‖q + t * v_q‖ < spread * R
  R_lo : ‖Q + t * v_Q‖ ≤ 4 * spread * R
  R_hi : R ≤ 4 * spread * ‖Q + t * v_Q‖
  Q_lo : (19 / 20) * ‖Q‖ ≤ ‖Q + t * v_Q‖
  Q_hi : ‖Q + t * v_Q‖ ≤ (21 / 20) * ‖Q‖
  Q_gt8 : 8 < ‖Q‖
  tv_q_lt1 : ‖t * v_q‖ < 1
  tv_Q_lt1 : ‖t * v_Q‖ < 1

lemma derivStep_perturbed_mem {a : ℕ} (d : ℕ) (radius : ℝ)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_w : ℝ}
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {V : Bool → Set (ℂ × ℂ)}
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a) :
    ∃ η T_geom : ℝ, 0 < η ∧ 0 ≤ T_geom ∧
      ∀ (upper : Bool) {q Q : ℂ} {w : ComplexSpace a} {R : ℝ},
        (q, Q) ∈ ratioClockRoom κ' θ' s' α' upper → T_geom < ‖Q‖ →
        w ∈ room' → ‖Q‖ ≤ 4 * spread' * R → R ≤ 4 * spread' * ‖Q‖ →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
          PerturbedClockMem d radius κ θ s α room U₀ spread V upper R q Q v_q v_Q w v_w t := by
  obtain ⟨δ_cl, T₀, hδ_cl, hT₀, hball_cl⟩ :=
    ratioClockRoom_ball_subset hκ hκ_lt hθ hθ_lt hs_lt hα' hα_lt
  obtain ⟨T_V, hT_V⟩ := hV
  obtain ⟨T_arg, hT_arg⟩ := harg_clocks
  let M_v : ℝ := ‖v_q‖ + ‖v_Q‖ + ‖v_w‖ + 1
  have hM_v : 0 < M_v := by dsimp [M_v]; positivity
  let η : ℝ := min (1 / (4 * M_v)) (min (δ_cl / (4 * M_v)) (δ_w / (4 * M_v)))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let δ_cross : ℝ := κ * spread - 4 * spread'
  have hδ_cross : 0 < δ_cross := sub_pos.mpr hcross
  let δ_sp : ℝ := spread - spread'
  have hδ_sp : 0 < δ_sp := sub_pos.mpr hsp_lt
  have hsp : 0 < spread := lt_of_lt_of_le zero_lt_one (hsp'.trans hsp_lt.le)
  have hsp'_pos : 0 < spread' := lt_of_lt_of_le zero_lt_one hsp'
  let T_geom : ℝ := max (max T₀ 20)
    (max (max T_V T_arg + 2) (max (4 * spread' / δ_cross) (spread / δ_sp)))
  have hT_geom : 0 ≤ T_geom :=
    le_trans (by norm_num : (0 : ℝ) ≤ 20) (le_trans (le_max_right T₀ 20) (le_max_left _ _))
  refine ⟨η, T_geom, hη, hT_geom, fun upper q Q w R hqQ hQT hw hR1 hR2 t ht => ?_⟩
  have ht_lt : ‖t‖ < 2 * η := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have htM_half : ‖t‖ * M_v < 1 / 2 := by
    have h1 : η ≤ 1 / (4 * M_v) := min_le_left _ _
    calc ‖t‖ * M_v < (2 * η) * M_v := mul_lt_mul_of_pos_right ht_lt hM_v
      _ ≤ (2 * (1 / (4 * M_v))) * M_v := mul_le_mul_of_nonneg_right (by linarith) hM_v.le
      _ = 1 / 2 := by field_simp [hM_v.ne']; ring
  have htM_cl : ‖t‖ * M_v < δ_cl := by
    have h1 : η ≤ δ_cl / (4 * M_v) := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖t‖ * M_v < (2 * η) * M_v := mul_lt_mul_of_pos_right ht_lt hM_v
      _ ≤ (2 * (δ_cl / (4 * M_v))) * M_v := mul_le_mul_of_nonneg_right (by linarith) hM_v.le
      _ = δ_cl / 2 := by field_simp [hM_v.ne']; ring
      _ < δ_cl := half_lt_self hδ_cl
  have htM_w : ‖t‖ * M_v < δ_w := by
    have h1 : η ≤ δ_w / (4 * M_v) := (min_le_right _ _).trans (min_le_right _ _)
    calc ‖t‖ * M_v < (2 * η) * M_v := mul_lt_mul_of_pos_right ht_lt hM_v
      _ ≤ (2 * (δ_w / (4 * M_v))) * M_v := mul_le_mul_of_nonneg_right (by linarith) hM_v.le
      _ = δ_w / 2 := by field_simp [hM_v.ne']; ring
      _ < δ_w := half_lt_self hδ_w
  have htv_q_M : ‖t * v_q‖ ≤ ‖t‖ * M_v := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by dsimp [M_v]; linarith [norm_nonneg v_Q, norm_nonneg v_w]) (norm_nonneg t)
  have htv_Q_M : ‖t * v_Q‖ ≤ ‖t‖ * M_v := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by dsimp [M_v]; linarith [norm_nonneg v_q, norm_nonneg v_w]) (norm_nonneg t)
  have htv_w_M : ‖t • v_w‖ ≤ ‖t‖ * M_v := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (by dsimp [M_v]; linarith [norm_nonneg v_q, norm_nonneg v_Q]) (norm_nonneg t)
  have htv_q_lt1 : ‖t * v_q‖ < 1 := by linarith
  have htv_Q_lt1 : ‖t * v_Q‖ < 1 := by linarith
  have hQT₀ : T₀ < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_left T₀ 20).trans (le_max_left _ _)) hQT
  have hQ20 : 20 < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_right T₀ 20).trans (le_max_left _ _)) hQT
  have hQ_VA : max T_V T_arg + 2 < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hQT
  have hQ_cross : 4 * spread' / δ_cross < ‖Q‖ :=
    lt_of_le_of_lt
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hQT
  have hQ_sp : spread / δ_sp < ‖Q‖ :=
    lt_of_le_of_lt
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hQT
  have hp_ball : (q + t * v_q, Q + t * v_Q) ∈ Metric.ball (q, Q) δ_cl := by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
    exact max_lt (htv_q_M.trans_lt htM_cl) (htv_Q_M.trans_lt htM_cl)
  have hcl : (q + t * v_q, Q + t * v_Q) ∈ ratioClockRoom κ θ s α upper :=
    hball_cl upper hqQ hQT₀ _ hp_ball
  have hQ'_low : ‖Q‖ - 1 < ‖Q + t * v_Q‖ := by
    have htri : ‖Q‖ ≤ ‖Q + t * v_Q‖ + ‖-(t * v_Q)‖ := by
      simpa using norm_add_le (Q + t * v_Q) (-(t * v_Q))
    rw [norm_neg] at htri
    linarith
  have hQ'_high : ‖Q + t * v_Q‖ < ‖Q‖ + 1 :=
    (norm_add_le Q (t * v_Q)).trans_lt (by linarith)
  have hslit := mem_slitPlane_of_ratioClockRoom (by linarith : 0 < θ) (lt_trans hα' hα_lt) hcl
  have hw_mem : w + t • v_w ∈ room := by
    apply hroom w hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact htv_w_M.trans_lt htM_w
  refine
    { clock_mem := hcl
      inner_mem := ⟨hcl.1, hcl.2.2.2.1⟩
      q_slit := hslit.1
      Q_slit := hslit.2
      V_mem := hT_V upper hcl (by linarith [le_max_left T_V T_arg])
      arg_mem := hT_arg upper hcl (by linarith [le_max_right T_V T_arg])
      room_mem := hw_mem
      U₀_mem := hrm_U₀ hw_mem
      q_spread := ?_
      R_lo := ?_
      R_hi := ?_
      Q_lo := by linarith
      Q_hi := by linarith
      Q_gt8 := by linarith
      tv_q_lt1 := htv_q_lt1
      tv_Q_lt1 := htv_Q_lt1 }
  · have h1 : 4 * spread' < δ_cross * ‖Q‖ := by
      have := (div_lt_iff₀ hδ_cross).mp hQ_cross
      linarith
    have h2 : 4 * spread' < δ_cross * (4 * spread' * R) :=
      h1.trans_le (mul_le_mul_of_nonneg_left hR1 hδ_cross.le)
    have hR_cross : 1 < δ_cross * R := by
      have h4sp : 0 < 4 * spread' := by positivity
      nlinarith
    have hκ_pos : 0 < κ := by linarith
    have hratio : κ * ‖q + t * v_q‖ < ‖Q + t * v_Q‖ := hcl.2.1
    have hsum_R : 4 * spread' * R + δ_cross * R = κ * (spread * R) := by
      dsimp [δ_cross]; ring
    have hκ_lt_R : κ * ‖q + t * v_q‖ < κ * (spread * R) := by linarith
    exact lt_of_mul_lt_mul_left hκ_lt_R hκ_pos.le
  · have h1 : spread < δ_sp * ‖Q‖ := by
      have := (div_lt_iff₀ hδ_sp).mp hQ_sp
      linarith
    have h2 : spread' < δ_sp * (4 * spread' * R) :=
      (hsp_lt.trans h1).trans_le (mul_le_mul_of_nonneg_left hR1 hδ_sp.le)
    have h4R : 1 < 4 * δ_sp * R := by nlinarith
    have hsum_R : 4 * spread' * R + 4 * δ_sp * R = 4 * spread * R := by
      dsimp [δ_sp]; ring
    linarith
  · have h1 : spread < δ_sp * ‖Q‖ := by
      have := (div_lt_iff₀ hδ_sp).mp hQ_sp
      linarith
    have h2 : spread' * ‖Q‖ < spread * (‖Q‖ - 1) := by
      dsimp [δ_sp] at h1; linarith
    have h3 : 4 * spread * (‖Q‖ - 1) ≤ 4 * spread * ‖Q + t * v_Q‖ :=
      mul_le_mul_of_nonneg_left hQ'_low.le (by positivity)
    linarith

lemma norm_exp_neg_sub_perturbed {q Q v_q v_Q t : ℂ} (K : ℕ)
    (htq : ‖t * v_q‖ < 1) (htQ : ‖t * v_Q‖ < 1) :
    ‖Complex.exp (-((Q + t * v_Q) - (q + t * v_q)))‖ ^ (K + 1) ≤
      Real.exp 2 ^ (K + 1) * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) := by
  have hsplit : -((Q + t * v_Q) - (q + t * v_q)) = -(Q - q) + (t * v_q - t * v_Q) := by ring
  have hnorm_le : ‖Complex.exp (-((Q + t * v_Q) - (q + t * v_q)))‖ ≤
      Real.exp 2 * ‖Complex.exp (-(Q - q))‖ := by
    rw [hsplit, Complex.exp_add, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (t * v_q - t * v_Q).re ≤ ‖t * v_q - t * v_Q‖ := Complex.re_le_norm _
      _ ≤ ‖t * v_q‖ + ‖t * v_Q‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  calc ‖Complex.exp (-((Q + t * v_Q) - (q + t * v_q)))‖ ^ (K + 1)
      ≤ (Real.exp 2 * ‖Complex.exp (-(Q - q))‖) ^ (K + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le _
    _ = Real.exp 2 ^ (K + 1) * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) := mul_pow _ _ _

lemma rpow_neg_log_perturbed_le {d : ℕ} (hd : 0 < d) (N : ℕ) {Q Q' : ℂ}
    (hQ8 : 8 < ‖Q‖) (hlo : (19 / 20) * ‖Q‖ ≤ ‖Q'‖) (hhi : ‖Q'‖ ≤ (21 / 20) * ‖Q‖) :
    (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N ≤
      (4 : ℝ) ^ N * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < (1 : ℝ) / d := div_pos one_pos hd_pos
  have hexp_le1 : (1 : ℝ) / d ≤ 1 := div_le_one_of_le₀ hd_ge1 hd_pos.le
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ'_pos : 0 < ‖Q'‖ := by linarith
  have hlo2 : (1 / 2 : ℝ) * ‖Q‖ ≤ ‖Q'‖ := by linarith
  have hhi2 : ‖Q'‖ ≤ 2 * ‖Q‖ := by linarith
  have hrpow_le : ‖Q'‖ ^ (-(1 : ℝ) / d) ≤ 2 * ‖Q‖ ^ (-(1 : ℝ) / d) := by
    have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / d) := by
      have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hexp_le1
      rwa [Real.rpow_one] at h
    have hpos_pow : (1 / 2 : ℝ) * ‖Q‖ ^ ((1 : ℝ) / d) ≤ ‖Q'‖ ^ ((1 : ℝ) / d) := by
      calc (1 / 2 : ℝ) * ‖Q‖ ^ ((1 : ℝ) / d)
          ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / d) * ‖Q‖ ^ ((1 : ℝ) / d) :=
            mul_le_mul_of_nonneg_right hhalf_pow (by positivity)
        _ = ((1 / 2 : ℝ) * ‖Q‖) ^ ((1 : ℝ) / d) :=
            (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hQ_pos.le).symm
        _ ≤ ‖Q'‖ ^ ((1 : ℝ) / d) :=
            Real.rpow_le_rpow (by positivity) hlo2 hexp_pos.le
    have hQd_pos : 0 < ‖Q‖ ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hQ_pos _
    have hinv := inv_anti₀ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hQd_pos) hpos_pow
    rw [mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hinv
    rw [neg_div, Real.rpow_neg hQ'_pos.le, Real.rpow_neg hQ_pos.le]
    exact hinv
  have hlog_Q_nn : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg (by linarith)
  have hlog_Q'_nn : 0 ≤ 1 + Real.log ‖Q'‖ := by
    have : 1 ≤ ‖Q'‖ := by linarith
    linarith [Real.log_nonneg this]
  have hlog_le : 1 + Real.log ‖Q'‖ ≤ 2 * (1 + Real.log ‖Q‖) := by
    have hl1 : Real.log ‖Q'‖ ≤ Real.log (2 * ‖Q‖) := Real.log_le_log hQ'_pos hhi2
    rw [Real.log_mul (by norm_num) hQ_pos.ne'] at hl1
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hprod : ‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖) ≤
      4 * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) := by
    calc ‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)
        ≤ (2 * ‖Q‖ ^ (-(1 : ℝ) / d)) * (2 * (1 + Real.log ‖Q‖)) :=
          mul_le_mul hrpow_le hlog_le hlog_Q'_nn (by positivity)
      _ = 4 * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) := by ring
  calc (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N
      ≤ (4 * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖))) ^ N :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) hlog_Q'_nn) hprod N
    _ = (4 : ℝ) ^ N * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := mul_pow _ _ _

lemma derivStep_fringe_remainder {a d : ℕ} (hd : 0 < d)
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_lt : radius' < radius)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_in δ_w : ℝ}
    (hδ_in : 0 < δ_in)
    (hin_ball : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper,
      Metric.ball q δ_in ⊆ additiveInnerRoom θ α upper)
    (hin_gt : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper, 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {V : Bool → Set (ℂ × ℂ)} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (hF : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ V upper ∧ p.2.2 ∈ U₀})
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (B : AdditiveChargeDescriptionFull d radius (ratioClockRoom κ θ s α)
      (additiveInnerRoom θ α) room spread F)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (upper : Bool) (K : ℕ) :
    let hsp'_pos : 0 < spread' := lt_of_lt_of_le zero_lt_one hsp'
    let basePiece := fun n π => KernelPiece.ofBase B upper n π
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ ratioClockRoom κ' θ' s' α' upper → T < ‖Q‖ →
        ∀ w ∈ room', ∀ R : ℝ, ‖Q‖ ≤ 4 * spread' * R → R ≤ 4 * spread' * ‖Q‖ →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖fderiv ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
              (q, Q, w) (v_q, v_Q, v_w) -
            chargeFringeSum d
              (fun n => derivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n) (basePiece n))
              (fun n π' => (derivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n)
                (basePiece n) π').fringe)
              K J R q Q w‖ ≤
            constant * ((1 + ‖Q‖) ^ constant * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
              Real.exp (-(decay * ‖Q‖))) := by
  intro hsp'_pos basePiece
  obtain ⟨η, T_geom, hη, _, hmem⟩ := derivStep_perturbed_mem d radius hκ hκ_lt hθ hθ_lt hs_lt
    hα' hα_lt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hV harg_clocks v_q v_Q v_w
  obtain ⟨p₀, hp₀, hrem⟩ := B.fringe_remainder upper K
  refine ⟨(5 / 6) * p₀, by positivity, fun p hp hp_le => ?_⟩
  obtain ⟨T₁, d₁, C₁, hd₁, hC₁, hb₁⟩ := hrem ((4 / 5) * p) (by positivity) (by linarith)
  obtain ⟨T₂, d₂, C₂, hd₂, hC₂, hb₂⟩ := hrem ((6 / 5) * p) (by positivity) (by linarith)
  let T' : ℝ := max T_geom (max T₁ T₂ + 2)
  let d' : ℝ := (19 / 20) * min d₁ d₂
  have hd' : 0 < d' := mul_pos (by norm_num) (lt_min hd₁ hd₂)
  let C_max : ℝ := max C₁ C₂
  have hC_max : 0 < C_max := lt_max_of_lt_left hC₁
  let M_fac : ℝ := (2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1) + 1
  have hM_fac : 0 < M_fac := by dsimp [M_fac]; positivity
  let C' : ℝ := max C_max (M_fac * C_max / η)
  have hC' : 0 < C' := lt_max_of_lt_left hC_max
  refine ⟨T', d', C', hd', hC', fun q Q hqQ hQT w hw R hR1 hR2 J hJ1 hJ2 => ?_⟩
  have hQT_geom : T_geom < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQT
  have hQT_12 : max T₁ T₂ + 2 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQT
  let G_F : ℂ × ℂ × ComplexSpace a → ℂ := fun pt => F pt.1 pt.2.1 pt.2.2
  let g : ℂ → ℂ := fun t => F (q + t * v_q) (Q + t * v_Q) (w + t • v_w) -
    chargeFringeSum d (B.prefactors upper) (B.fringe upper) K J R
      (q + t * v_q) (Q + t * v_Q) (w + t • v_w)
  have hF_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => F (q + u * v_q) (Q + u * v_Q) (w + u • v_w))
        (fderiv ℂ G_F (q + t * v_q, Q + t * v_Q, w + t • v_w) (v_q, v_Q, v_w)) t := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    have hd_F : DifferentiableAt ℂ G_F (q + t * v_q, Q + t * v_Q, w + t • v_w) :=
      (hF upper (q + t * v_q, Q + t * v_Q, w + t • v_w) ⟨hm.V_mem, hm.U₀_mem⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q + u * v_q, Q + u * v_Q, w + u • v_w))
        (v_q, v_Q, v_w) t :=
      hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_q).const_add q)
        (hasDerivAt_prodMk (by simpa using ((hasDerivAt_id t).mul_const v_Q).const_add Q)
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_F.hasFDerivAt hlin rfl
  have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      AnalyticAt ℂ
        (fun u : ℂ => chargeFringeSum d (B.prefactors upper) (B.fringe upper) K J R
          (q + u * v_q) (Q + u * v_Q) (w + u • v_w)) t := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    exact analyticAt_chargeFringeSum
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      hm.q_slit hm.Q_slit d (B.prefactors upper) (B.fringe upper) K J R
      (fun n _ π _ j _ => B.fringe_analytic upper n π j R
        (q + t * v_q, chargeArguments d (q + t * v_q) (Q + t * v_Q), w + t • v_w)
        ⟨hm.inner_mem, hm.q_spread, hm.arg_mem, hm.room_mem⟩)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
    ((hF_hd t ht).differentiableAt.sub (hsum_an t ht).differentiableAt).differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hm0 := hmem upper hqQ hQT_geom hw hR1 hR2 0 h0_2
  have hg_deriv0 : deriv g 0 =
      fderiv ℂ G_F (q, Q, w) (v_q, v_Q, v_w) -
        chargeFringeSum d
          (fun n => derivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
            (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n) (basePiece n))
          (fun n π' => (derivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
            (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n)
            (basePiece n) π').fringe)
          K J R q Q w := by
    have h1 : HasDerivAt (fun u : ℂ => F (q + u * v_q) (Q + u * v_Q) (w + u • v_w))
        (fderiv ℂ G_F (q, Q, w) (v_q, v_Q, v_w)) 0 := by
      simpa using hF_hd 0 h0_2
    have h2 : HasDerivAt
        (fun u : ℂ => chargeFringeSum d (B.prefactors upper) (B.fringe upper) K J R
          (q + u * v_q) (Q + u * v_Q) (w + u • v_w)) _ 0 :=
      hasDerivAt_chargeFringeSum_slice hd K J hr' hr_lt hsp'_pos hsp_lt
        hδ_in (hin_ball upper) (hin_gt upper) hδ_w hroom v_q v_Q v_w
        (B.prefactors upper) basePiece ⟨hqQ.1, hqQ.2.2.2.1⟩
        (by simpa using hm0.q_spread) (by simpa using hm0.q_slit)
        (by simpa using hm0.Q_slit) (by simpa using hm0.arg_mem) hw
    exact (h1.sub h2).deriv
  have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      ‖g t‖ ≤ M_fac * C_max *
        ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) + Real.exp (-(d' * ‖Q‖))) := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    let q' := q + t * v_q
    let Q' := Q + t * v_Q
    let w' := w + t • v_w
    have hQ'_gt_12 : max T₁ T₂ < ‖Q'‖ := by
      have htri : ‖Q‖ ≤ ‖Q'‖ + ‖-(t * v_Q)‖ := by
        simpa [Q'] using norm_add_le (Q + t * v_Q) (-(t * v_Q))
      rw [norm_neg] at htri
      linarith [hm.tv_Q_lt1]
    have h1Q'_le : 1 + ‖Q'‖ ≤ 2 * (1 + ‖Q‖) := by
      have htri : ‖Q'‖ ≤ ‖Q‖ + ‖t * v_Q‖ := norm_add_le Q (t * v_Q)
      linarith [hm.tv_Q_lt1, norm_nonneg Q]
    have hpow_Q' : ∀ {Ci : ℝ}, 0 ≤ Ci → Ci ≤ C_max →
        (1 + ‖Q'‖) ^ Ci ≤ (2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C' := by
      intro Ci hCi hCi_le
      calc (1 + ‖Q'‖) ^ Ci
          ≤ (1 + ‖Q'‖) ^ C_max :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg Q']) hCi_le
        _ ≤ (2 * (1 + ‖Q‖)) ^ C_max :=
            Real.rpow_le_rpow (by positivity) h1Q'_le hC_max.le
        _ = (2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C_max :=
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith [norm_nonneg Q] : 0 ≤ 1 + ‖Q‖)
        _ ≤ (2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg Q]) (le_max_left _ _))
              (by positivity)
    have hexp_K := norm_exp_neg_sub_perturbed (q := q) (Q := Q) K hm.tv_q_lt1 hm.tv_Q_lt1
    have h1_le_M : 1 ≤ M_fac := by
      dsimp [M_fac]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1) by positivity]
    rcases admissible_two_proportions hp hm.Q_lo hm.Q_hi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
    · have hb_t := hb₁ q' Q' hm.clock_mem
        (lt_of_le_of_lt (le_max_left T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi J ha1 ha2
      have hterm1 : (1 + ‖Q'‖) ^ C₁ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) ≤
          M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by
        calc (1 + ‖Q'‖) ^ C₁ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1)
            ≤ ((2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C') *
                (Real.exp 2 ^ (K + 1) * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul (hpow_Q' hC₁.le (le_max_left _ _)) hexp_K (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1)) *
                ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by ring
          _ ≤ M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul_of_nonneg_right (by dsimp [M_fac]; linarith) (by positivity)
      have hterm2 : Real.exp (-(d₁ * ‖Q'‖)) ≤ M_fac * Real.exp (-(d' * ‖Q‖)) := by
        have hexp_d : Real.exp (-(d₁ * ‖Q'‖)) ≤ Real.exp (-(d' * ‖Q‖)) := by
          apply Real.exp_le_exp.mpr
          have hmin : min d₁ d₂ * ‖Q‖ ≤ d₁ * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg Q)
          have hlo_d : d₁ * ((19 / 20) * ‖Q‖) ≤ d₁ * ‖Q'‖ :=
            mul_le_mul_of_nonneg_left hm.Q_lo hd₁.le
          dsimp [d']; linarith
        exact hexp_d.trans (le_mul_of_one_le_left (Real.exp_nonneg _) h1_le_M)
      calc ‖g t‖
          ≤ C₁ * ((1 + ‖Q'‖) ^ C₁ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) +
              Real.exp (-(d₁ * ‖Q'‖))) := hb_t
        _ ≤ C_max * (M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) +
              M_fac * Real.exp (-(d' * ‖Q‖))) :=
            mul_le_mul (le_max_left C₁ C₂) (add_le_add hterm1 hterm2)
              (by positivity) hC_max.le
        _ = M_fac * C_max *
              ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
                Real.exp (-(d' * ‖Q‖))) := by ring
    · have hb_t := hb₂ q' Q' hm.clock_mem
        (lt_of_le_of_lt (le_max_right T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi J hb1_J hb2_J
      have hterm1 : (1 + ‖Q'‖) ^ C₂ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) ≤
          M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by
        calc (1 + ‖Q'‖) ^ C₂ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1)
            ≤ ((2 : ℝ) ^ C_max * (1 + ‖Q‖) ^ C') *
                (Real.exp 2 ^ (K + 1) * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul (hpow_Q' hC₂.le (le_max_right _ _)) hexp_K (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ C_max * Real.exp 2 ^ (K + 1)) *
                ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) := by ring
          _ ≤ M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) :=
              mul_le_mul_of_nonneg_right (by dsimp [M_fac]; linarith) (by positivity)
      have hterm2 : Real.exp (-(d₂ * ‖Q'‖)) ≤ M_fac * Real.exp (-(d' * ‖Q‖)) := by
        have hexp_d : Real.exp (-(d₂ * ‖Q'‖)) ≤ Real.exp (-(d' * ‖Q‖)) := by
          apply Real.exp_le_exp.mpr
          have hmin : min d₁ d₂ * ‖Q‖ ≤ d₂ * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg Q)
          have hlo_d : d₂ * ((19 / 20) * ‖Q‖) ≤ d₂ * ‖Q'‖ :=
            mul_le_mul_of_nonneg_left hm.Q_lo hd₂.le
          dsimp [d']; linarith
        exact hexp_d.trans (le_mul_of_one_le_left (Real.exp_nonneg _) h1_le_M)
      calc ‖g t‖
          ≤ C₂ * ((1 + ‖Q'‖) ^ C₂ * ‖Complex.exp (-(Q' - q'))‖ ^ (K + 1) +
              Real.exp (-(d₂ * ‖Q'‖))) := hb_t
        _ ≤ C_max * (M_fac * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1)) +
              M_fac * Real.exp (-(d' * ‖Q‖))) :=
            mul_le_mul (le_max_right C₁ C₂) (add_le_add hterm1 hterm2)
              (by positivity) hC_max.le
        _ = M_fac * C_max *
              ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
                Real.exp (-(d' * ‖Q‖))) := by ring
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
  rw [hg_deriv0] at hcauchy
  calc ‖_‖
      ≤ (M_fac * C_max *
          ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
            Real.exp (-(d' * ‖Q‖)))) / η := hcauchy
    _ = (M_fac * C_max / η) *
          ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
            Real.exp (-(d' * ‖Q‖))) := by ring
    _ ≤ C' * ((1 + ‖Q‖) ^ C' * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
          Real.exp (-(d' * ‖Q‖))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma derivStep_bounded_transition {a d : ℕ} (hd : 0 < d)
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_lt : radius' < radius)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_in δ_w : ℝ}
    (hδ_in : 0 < δ_in)
    (hin_ball : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper,
      Metric.ball q δ_in ⊆ additiveInnerRoom θ α upper)
    (hin_gt : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper, 1 < ‖q‖)
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {V : Bool → Set (ℂ × ℂ)} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (B : AdditiveChargeDescriptionFull d radius (ratioClockRoom κ θ s α)
      (additiveInnerRoom θ α) room spread F)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a)
    (upper : Bool) (n : ℕ) (B_q : ℝ) (N : ℕ) (hN : 0 < N) :
    let hsp'_pos : 0 < spread' := lt_of_lt_of_le zero_lt_one hsp'
    let hin_sub : additiveInnerRoom θ' α' upper ⊆ additiveInnerRoom θ α upper :=
      fun q hq => hin_ball upper q hq (Metric.mem_ball_self hδ_in)
    let hrm_sub : room' ⊆ room := fun w hw => hroom w hw (Metric.mem_ball_self hδ_w)
    let basePiece := fun π => KernelPiece.ofBase B upper n π
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T constant : ℝ, 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ ratioClockRoom κ' θ' s' α' upper → ‖q‖ ≤ B_q → T < ‖Q‖ →
        ∀ w ∈ room', ∀ R : ℝ, ‖Q‖ ≤ 4 * spread' * R → R ≤ 4 * spread' * ‖Q‖ →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖chargeFringeTerm d
              (derivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n) basePiece)
              (fun π' => (derivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
                (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n)
                basePiece π').fringe)
              J R q Q w -
            chargeBoundedTerm d N
              (derivBoundedPrefactors d n hin_sub hrm_sub v_q v_Q v_w
                (B.boundedPrefactors upper n) (B.boundedFormal upper n)
                (B.boundedFormal_analytic upper n))
              (fun π' => (derivBoundedPiece d n hin_sub hrm_sub v_q v_Q v_w
                (B.boundedPrefactors upper n) (B.boundedFormal upper n)
                (B.boundedFormal_analytic upper n) π').coeff)
              q Q w‖ ≤
            constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
  intro hsp'_pos hin_sub hrm_sub basePiece
  obtain ⟨η, T_geom, hη, _, hmem⟩ := derivStep_perturbed_mem d radius hκ hκ_lt hθ hθ_lt hs_lt
    hα' hα_lt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hV harg_clocks v_q v_Q v_w
  obtain ⟨p₀, hp₀, hbt⟩ := B.bounded_transition upper n (B_q + 1) N hN
  refine ⟨(5 / 6) * p₀, by positivity, fun p hp hp_le => ?_⟩
  obtain ⟨T₁, C₁, hC₁, hb₁⟩ := hbt ((4 / 5) * p) (by positivity) (by linarith)
  obtain ⟨T₂, C₂, hC₂, hb₂⟩ := hbt ((6 / 5) * p) (by positivity) (by linarith)
  let T' : ℝ := max T_geom (max T₁ T₂ + 2)
  let M_exp : ℝ := Real.exp ((n : ℝ) * ‖v_q - v_Q‖ * (2 * η))
  have hM_exp : 0 < M_exp := Real.exp_pos _
  let C_max : ℝ := max C₁ C₂
  have hC_max : 0 < C_max := lt_max_of_lt_left hC₁
  let C' : ℝ := M_exp * (4 : ℝ) ^ N * C_max / η
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨T', C', hC', fun q Q hqQ hqB hQT w hw R hR1 hR2 J hJ1 hJ2 => ?_⟩
  have hQT_geom : T_geom < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQT
  have hQT_12 : max T₁ T₂ + 2 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQT
  let g : ℂ → ℂ := fun t =>
    Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
      (chargeFringeTerm d (B.prefactors upper n) (B.fringe upper n) J R
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w) -
        chargeBoundedTerm d N (B.boundedPrefactors upper n) (B.boundedFormal upper n)
          (q + t * v_q) (Q + t * v_Q) (w + t • v_w))
  have hg_an : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η), AnalyticAt ℂ g t := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    have hexp_an : AnalyticAt ℂ (fun u : ℂ => Complex.exp ((n : ℂ) * (v_q - v_Q) * u)) t :=
      (analyticAt_const.mul analyticAt_id).cexp'
    have hfr_an := analyticAt_chargeFringeTerm
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      hm.q_slit hm.Q_slit d (B.prefactors upper n) (B.fringe upper n) J R
      (fun π _ j _ => B.fringe_analytic upper n π j R
        (q + t * v_q, chargeArguments d (q + t * v_q) (Q + t * v_Q), w + t • v_w)
        ⟨hm.inner_mem, hm.q_spread, hm.arg_mem, hm.room_mem⟩)
    have hbd_an := analyticAt_chargeBoundedTerm
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      hm.Q_slit d N (B.boundedPrefactors upper n) (B.boundedFormal upper n)
      (fun π _ κ => B.boundedFormal_analytic upper n π κ
        (q + t * v_q, w + t • v_w) ⟨hm.inner_mem, hm.room_mem⟩)
    exact hexp_an.mul (hfr_an.sub hbd_an)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
    fun t ht => (hg_an t ht).differentiableAt.differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hm0 := hmem upper hqQ hQT_geom hw hR1 hR2 0 h0_2
  have hg_deriv0 : deriv g 0 =
      chargeFringeTerm d
        (derivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
          (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n) basePiece)
        (fun π' => (derivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper)
          (hin_gt upper) hδ_w hroom v_q v_Q v_w (B.prefactors upper n)
          basePiece π').fringe)
        J R q Q w -
      chargeBoundedTerm d N
        (derivBoundedPrefactors d n hin_sub hrm_sub v_q v_Q v_w
          (B.boundedPrefactors upper n) (B.boundedFormal upper n)
          (B.boundedFormal_analytic upper n))
        (fun π' => (derivBoundedPiece d n hin_sub hrm_sub v_q v_Q v_w
          (B.boundedPrefactors upper n) (B.boundedFormal upper n)
          (B.boundedFormal_analytic upper n) π').coeff)
        q Q w := by
    have h1 := hasDerivAt_chargeFringeTerm_exp_slice hd n J hr' hr_lt hsp'_pos hsp_lt
      hδ_in (hin_ball upper) (hin_gt upper) hδ_w hroom v_q v_Q v_w
      (B.prefactors upper n) basePiece ⟨hqQ.1, hqQ.2.2.2.1⟩
      (by simpa using hm0.q_spread) (by simpa using hm0.q_slit)
      (by simpa using hm0.Q_slit) (by simpa using hm0.arg_mem) hw
    have h2 := hasDerivAt_chargeBoundedTerm_exp_slice hd n N hin_sub hrm_sub v_q v_Q v_w
      (B.boundedPrefactors upper n) (B.boundedFormal upper n)
      (B.boundedFormal_analytic upper n) ⟨hqQ.1, hqQ.2.2.2.1⟩
      (by simpa using hm0.Q_slit) hw
    have hg_eq : g = fun t =>
        (Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeFringeTerm d (B.prefactors upper n) (B.fringe upper n) J R
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) -
        (Complex.exp ((n : ℂ) * (v_q - v_Q) * t) *
          chargeBoundedTerm d N (B.boundedPrefactors upper n) (B.boundedFormal upper n)
            (q + t * v_q) (Q + t * v_Q) (w + t • v_w)) := by
      funext t; dsimp [g]; ring
    rw [hg_eq]
    exact (h1.sub h2).deriv
  have hg_bound : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      ‖g t‖ ≤ M_exp * (4 : ℝ) ^ N * C_max *
        (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
    intro t ht
    have hm := hmem upper hqQ hQT_geom hw hR1 hR2 t ht
    have ht_lt : ‖t‖ < 2 * η := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hexp_le : ‖Complex.exp ((n : ℂ) * (v_q - v_Q) * t)‖ ≤ M_exp := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc ((n : ℂ) * (v_q - v_Q) * t).re
          ≤ ‖(n : ℂ) * (v_q - v_Q) * t‖ := Complex.re_le_norm _
        _ = (n : ℝ) * ‖v_q - v_Q‖ * ‖t‖ := by
            rw [norm_mul, norm_mul, Complex.norm_natCast]
        _ ≤ (n : ℝ) * ‖v_q - v_Q‖ * (2 * η) :=
            mul_le_mul_of_nonneg_left ht_lt.le (by positivity)
    let q' := q + t * v_q
    let Q' := Q + t * v_Q
    let w' := w + t • v_w
    have hq'_B : ‖q'‖ ≤ B_q + 1 := by
      have htri : ‖q'‖ ≤ ‖q‖ + ‖t * v_q‖ := norm_add_le q (t * v_q)
      linarith [hm.tv_q_lt1]
    have hQ'_gt_12 : max T₁ T₂ < ‖Q'‖ := by
      have htri : ‖Q‖ ≤ ‖Q'‖ + ‖-(t * v_Q)‖ := by
        simpa [Q'] using norm_add_le (Q + t * v_Q) (-(t * v_Q))
      rw [norm_neg] at htri
      linarith [hm.tv_Q_lt1]
    have hpow_N := rpow_neg_log_perturbed_le hd N hm.Q_gt8 hm.Q_lo hm.Q_hi
    have hpow_N_nn : 0 ≤ (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N := by
      refine pow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg Q') _) ?_) N
      have h1Q' : 1 ≤ ‖Q'‖ := by linarith [hm.Q_gt8, hm.Q_lo]
      linarith [Real.log_nonneg h1Q']
    have hdiff_le : ‖chargeFringeTerm d (B.prefactors upper n) (B.fringe upper n) J R q' Q' w' -
        chargeBoundedTerm d N (B.boundedPrefactors upper n) (B.boundedFormal upper n) q' Q' w'‖ ≤
        (4 : ℝ) ^ N * C_max * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by
      rcases admissible_two_proportions hp hm.Q_lo hm.Q_hi hJ1 hJ2 with ⟨ha1, ha2⟩ | ⟨hb1_J, hb2_J⟩
      · have hb_t := hb₁ q' Q' hm.clock_mem hq'_B
          (lt_of_le_of_lt (le_max_left T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi J ha1 ha2
        calc _ ≤ C₁ * (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N := hb_t
          _ ≤ C_max * ((4 : ℝ) ^ N * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) :=
              mul_le_mul (le_max_left C₁ C₂) hpow_N hpow_N_nn hC_max.le
          _ = (4 : ℝ) ^ N * C_max * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by ring
      · have hb_t := hb₂ q' Q' hm.clock_mem hq'_B
          (lt_of_le_of_lt (le_max_right T₁ T₂) hQ'_gt_12) w' hm.room_mem R hm.R_lo hm.R_hi J hb1_J hb2_J
        calc _ ≤ C₂ * (‖Q'‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q'‖)) ^ N := hb_t
          _ ≤ C_max * ((4 : ℝ) ^ N * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) :=
              mul_le_mul (le_max_right C₁ C₂) hpow_N hpow_N_nn hC_max.le
          _ = (4 : ℝ) ^ N * C_max * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by ring
    dsimp only [g]
    rw [norm_mul]
    calc ‖Complex.exp ((n : ℂ) * (v_q - v_Q) * t)‖ * ‖_‖
        ≤ M_exp * ((4 : ℝ) ^ N * C_max *
            (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) :=
          mul_le_mul hexp_le hdiff_le (norm_nonneg _) hM_exp.le
      _ = M_exp * (4 : ℝ) ^ N * C_max *
            (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by ring
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff hg_bound (Metric.mem_ball_self hη)
  rw [hg_deriv0] at hcauchy
  calc ‖_‖
      ≤ (M_exp * (4 : ℝ) ^ N * C_max *
          (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) / η := hcauchy
    _ = C' * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N := by dsimp [C']; ring

def additiveChargeDescription_derivStep {a d : ℕ} (hd : 0 < d)
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_lt : radius' < radius)
    {κ θ s α κ' θ' s' α' : ℝ}
    (hκ : 3 ≤ κ) (hκ_lt : κ < κ')
    (hθ : 1 ≤ θ) (hθ_lt : θ < θ')
    (hs_lt : s < s')
    (hα' : 0 < α') (hα_lt : α' < α)
    {room room' U₀ : Set (ComplexSpace a)} {δ_w : ℝ}
    (hδ_w : 0 < δ_w) (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room) (hrm_U₀ : room ⊆ U₀)
    {spread spread' : ℝ} (hsp' : 1 ≤ spread') (hsp_lt : spread' < spread)
    (hcross : 4 * spread' < κ * spread)
    {V : Bool → Set (ℂ × ℂ)} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (hF : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ V upper ∧ p.2.2 ∈ U₀})
    (hV : ∃ T_V : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_V < ‖Q‖ → (q, Q) ∈ V upper)
    (harg_clocks : ∃ T_arg : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom κ θ s α upper → T_arg < ‖Q‖ →
        chargeArguments d q Q ∈ Metric.ball 0 radius)
    (B : AdditiveChargeDescriptionFull d radius (ratioClockRoom κ θ s α)
      (additiveInnerRoom θ α) room spread F)
    (v_q v_Q : ℂ) (v_w : ComplexSpace a) :
    AdditiveChargeDescriptionFull d radius' (ratioClockRoom κ' θ' s' α')
      (additiveInnerRoom θ' α') room' spread'
      (fun q Q w =>
        fderiv ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
          (q, Q, w) (v_q, v_Q, v_w)) :=
  have hsp'_pos : 0 < spread' := lt_of_lt_of_le zero_lt_one hsp'
  have hin_ex := innerRoom_ball_subset hθ hθ_lt hα' hα_lt hsp' hsp_lt
  let δ_in : ℝ := Classical.choose hin_ex
  have hδ_in_spec := Classical.choose_spec hin_ex
  have hδ_in : 0 < δ_in := hδ_in_spec.1
  have hin_ball : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper,
      Metric.ball q δ_in ⊆ additiveInnerRoom θ α upper := fun upper q hq q' hq' =>
    (hδ_in_spec.2 upper (‖q‖ + 1) hq
      (by nlinarith [norm_nonneg q, hsp'] : ‖q‖ < spread' * (‖q‖ + 1)) q' hq').1
  have hin_gt : ∀ upper : Bool, ∀ q ∈ additiveInnerRoom θ' α' upper, 1 < ‖q‖ :=
    fun _ q hq => lt_of_lt_of_le (lt_of_le_of_lt hθ (lt_trans hθ_lt hq.1)) (Complex.re_le_norm q)
  have hin_sub : ∀ upper : Bool, additiveInnerRoom θ' α' upper ⊆ additiveInnerRoom θ α upper :=
    fun upper q hq => hin_ball upper q hq (Metric.mem_ball_self hδ_in)
  have hrm_sub : room' ⊆ room := fun w hw => hroom w hw (Metric.mem_ball_self hδ_w)
  let piece (upper : Bool) (n : ℕ) (π' : ℤ × ℤ × ℕ × ℕ) :
      KernelPiece a radius' (additiveInnerRoom θ' α' upper) room' spread' :=
    derivKernelPiece d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper) (hin_gt upper)
      hδ_w hroom v_q v_Q v_w (B.prefactors upper n) (fun π => KernelPiece.ofBase B upper n π) π'
  let bpiece (upper : Bool) (n : ℕ) (π' : ℤ × ℕ) :
      BoundedPiece a (additiveInnerRoom θ' α' upper) room' :=
    derivBoundedPiece d n (hin_sub upper) hrm_sub v_q v_Q v_w
      (B.boundedPrefactors upper n) (B.boundedFormal upper n) (B.boundedFormal_analytic upper n) π'
  { prefactors := fun upper n =>
      derivPrefactors d n hr' hr_lt hsp'_pos hsp_lt hδ_in (hin_ball upper) (hin_gt upper)
        hδ_w hroom v_q v_Q v_w (B.prefactors upper n) (fun π => KernelPiece.ofBase B upper n π)
    fringe := fun upper n π' => (piece upper n π').fringe
    fringe_analytic := fun upper n π' => (piece upper n π').fringe_analytic
    fringe_gevrey := fun upper n π' => (piece upper n π').fringe_gevrey
    fringe_remainder := fun upper K =>
      derivStep_fringe_remainder hd hr' hr_lt hκ hκ_lt hθ hθ_lt hs_lt hα' hα_lt
        hδ_in hin_ball hin_gt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hF hV harg_clocks
        B v_q v_Q v_w upper K
    formal := fun upper n π' => (piece upper n π').formal
    formal_analytic := fun upper n π' => (piece upper n π').formal_analytic
    formal_bound := fun upper n π' => (piece upper n π').formal_bound
    inner_formal := fun upper n π' => (piece upper n π').inner_formal
    infinite := fun upper n π' => (piece upper n π').infinite
    infinite_analytic := fun upper n π' => (piece upper n π').infinite_analytic
    infinite_anchor := fun upper n π' => (piece upper n π').infinite_anchor
    infinite_formal := fun upper n π' => (piece upper n π').infinite_formal
    boundedPrefactors := fun upper n =>
      derivBoundedPrefactors d n (hin_sub upper) hrm_sub v_q v_Q v_w
        (B.boundedPrefactors upper n) (B.boundedFormal upper n) (B.boundedFormal_analytic upper n)
    boundedFormal := fun upper n π' => (bpiece upper n π').coeff
    boundedFormal_analytic := fun upper n π' => (bpiece upper n π').analytic
    bounded_transition := fun upper n B_q N hN =>
      derivStep_bounded_transition hd hr' hr_lt hκ hκ_lt hθ hθ_lt hs_lt hα' hα_lt
        hδ_in hin_ball hin_gt hδ_w hroom hrm_U₀ hsp' hsp_lt hcross hV harg_clocks
        B v_q v_Q v_w upper n B_q N hN }

lemma additiveInnerRoom_mono {θ θ' α α' : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ') (hα : α' ≤ α)
    (upper : Bool) :
    additiveInnerRoom θ' α' upper ⊆ additiveInnerRoom θ α upper := by
  intro q hq
  have hq_re : θ < q.re := lt_of_le_of_lt hθ hq.1
  have hq_pos : 0 < q.re := lt_of_le_of_lt hθ0 hq_re
  refine ⟨hq_re, ?_⟩
  have hmul : α' * q.re ≤ α * q.re := mul_le_mul_of_nonneg_right hα hq_pos.le
  linarith [hq.2]

lemma ratioClockRoom_eventually_subset {r₁ θ₁ s₁ α₁ r₂ θ₂ s₂ α₂ : ℝ} (hr₁ : 3 ≤ r₁)
    (hr : r₁ < r₂) (hθ₁ : 1 ≤ θ₁) (hθ : θ₁ < θ₂) (hs : s₁ < s₂) (hα₂ : 0 < α₂) (hα : α₂ < α₁) :
    ∃ T₀ : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ ratioClockRoom r₂ θ₂ s₂ α₂ upper → T₀ < ‖Q‖ →
        (q, Q) ∈ ratioClockRoom r₁ θ₁ s₁ α₁ upper := by
  obtain ⟨δ, T₀, hδ, _, hball⟩ := ratioClockRoom_ball_subset hr₁ hr hθ₁ hθ hs hα₂ hα
  exact ⟨T₀, fun upper q Q hqQ hQT => hball upper hqQ hQT (q, Q) (Metric.mem_ball_self hδ)⟩

def chargeDescription_mono {a d : ℕ}
    {radius radius' : ℝ} (hr' : 0 < radius') (hr_le : radius' ≤ radius)
    {clocks clocks' : Bool → Set (ℂ × ℂ)}
    (hcl : ∃ T_cl : ℝ, ∀ (upper : Bool) {q Q : ℂ},
      (q, Q) ∈ clocks' upper → T_cl < ‖Q‖ → (q, Q) ∈ clocks upper)
    {inner inner' : Bool → Set ℂ} (hin : ∀ upper, inner' upper ⊆ inner upper)
    {room room' : Set (ComplexSpace a)} (hrm : room' ⊆ room)
    {spread spread' : ℝ} (hsp' : 0 < spread') (hsp_le : spread' ≤ spread)
    {F F' : ℂ → ℂ → ComplexSpace a → ℂ} (hF_eq : F = F')
    (B : AdditiveChargeDescriptionFull d radius clocks inner room spread F) :
    AdditiveChargeDescriptionFull d radius' clocks' inner' room' spread' F' :=
  let piece (upper : Bool) (n : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
      KernelPiece a radius' (inner' upper) room' spread' :=
    KernelPiece.mono hr' hr_le (hin upper) hrm hsp' hsp_le (KernelPiece.ofBase B upper n π)
  { prefactors := B.prefactors
    fringe := B.fringe
    fringe_analytic := fun upper n π => (piece upper n π).fringe_analytic
    fringe_gevrey := fun upper n π => (piece upper n π).fringe_gevrey
    fringe_remainder := fun upper K => by
      obtain ⟨T_cl, hT_cl⟩ := hcl
      obtain ⟨prop₀, hprop₀, hrem⟩ := B.fringe_remainder upper K
      refine ⟨prop₀, hprop₀, fun prop hprop_pos hprop_le => ?_⟩
      obtain ⟨T, decay, constant, hdec, hconst, hb⟩ := hrem prop hprop_pos hprop_le
      refine ⟨max T T_cl, decay, constant, hdec, hconst,
        fun q Q hqQ hQT w hw R hR_low hR_up J hJ_low hJ_up => ?_⟩
      have hR_nn : 0 ≤ R := by nlinarith [norm_nonneg Q, hR_low, hsp']
      have hR_low_base : ‖Q‖ ≤ 4 * spread * R := by nlinarith [hR_low, hsp_le, hR_nn]
      have hR_up_base : R ≤ 4 * spread * ‖Q‖ := by nlinarith [hR_up, hsp_le, norm_nonneg Q]
      rw [← hF_eq]
      exact hb q Q (hT_cl upper hqQ (lt_of_le_of_lt (le_max_right _ _) hQT))
        (lt_of_le_of_lt (le_max_left _ _) hQT) w (hrm hw) R hR_low_base hR_up_base J hJ_low hJ_up
    formal := B.formal
    formal_analytic := fun upper n π => (piece upper n π).formal_analytic
    formal_bound := fun upper n π => (piece upper n π).formal_bound
    inner_formal := fun upper n π => (piece upper n π).inner_formal
    infinite := B.infinite
    infinite_analytic := fun upper n π => (piece upper n π).infinite_analytic
    infinite_anchor := fun upper n π => (piece upper n π).infinite_anchor
    infinite_formal := fun upper n π => (piece upper n π).infinite_formal
    boundedPrefactors := B.boundedPrefactors
    boundedFormal := B.boundedFormal
    boundedFormal_analytic := fun upper n π κ =>
      (B.boundedFormal_analytic upper n π κ).mono (Set.prod_mono (hin upper) hrm)
    bounded_transition := fun upper n B_q N hN => by
      obtain ⟨T_cl, hT_cl⟩ := hcl
      obtain ⟨prop₀, hprop₀, htr⟩ := B.bounded_transition upper n B_q N hN
      refine ⟨prop₀, hprop₀, fun prop hprop_pos hprop_le => ?_⟩
      obtain ⟨T, constant, hconst, hb⟩ := htr prop hprop_pos hprop_le
      refine ⟨max T T_cl, constant, hconst,
        fun q Q hqQ hqB hQT w hw R hR_low hR_up J hJ_low hJ_up => ?_⟩
      have hR_nn : 0 ≤ R := by nlinarith [norm_nonneg Q, hR_low, hsp']
      have hR_low_base : ‖Q‖ ≤ 4 * spread * R := by nlinarith [hR_low, hsp_le, hR_nn]
      have hR_up_base : R ≤ 4 * spread * ‖Q‖ := by nlinarith [hR_up, hsp_le, norm_nonneg Q]
      exact hb q Q (hT_cl upper hqQ (lt_of_le_of_lt (le_max_right _ _) hQT)) hqB
        (lt_of_le_of_lt (le_max_left _ _) hQT) w (hrm hw) R hR_low_base hR_up_base J hJ_low hJ_up }

def wordJetKappa (m k : ℕ) : ℝ :=
  if k = 0 then 3 else 4 - ((m - k : ℕ) : ℝ) / (2 * (m : ℝ) ^ 2)

lemma wordJetKappa_zero (m : ℕ) : wordJetKappa m 0 = 3 := rfl

lemma wordJetKappa_self {m : ℕ} (hm : 0 < m) : wordJetKappa m m = 4 := by
  have hm0 : m ≠ 0 := hm.ne'
  simp [wordJetKappa, hm0]

lemma wordJetKappa_gt_three {m k : ℕ} (hm : 0 < m) (hk0 : 0 < k) :
    3 < wordJetKappa m k := by
  have hk_ne : k ≠ 0 := hk0.ne'
  simp only [wordJetKappa, hk_ne, ite_false]
  have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsub_le : ((m - k : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
  have hdiv_lt : ((m - k : ℕ) : ℝ) / (2 * (m : ℝ) ^ 2) < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith
  linarith

lemma wordJetKappa_ge_three {m k : ℕ} (hm : 0 < m) : 3 ≤ wordJetKappa m k := by
  by_cases hk : k = 0
  · subst hk; simp [wordJetKappa]
  · exact (wordJetKappa_gt_three hm (Nat.pos_of_ne_zero hk)).le

lemma wordJetKappa_strictMono {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    wordJetKappa m k < wordJetKappa m (k + 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [wordJetKappa_zero]
    exact wordJetKappa_gt_three hm Nat.zero_lt_one
  · have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [wordJetKappa, hk0, hk1, ite_false]
    have hden_pos : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      positivity
    have hsub_lt : ((m - (k + 1) : ℕ) : ℝ) < ((m - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m - (k + 1) < m - k)
    have hdiv_lt := div_lt_div_of_pos_right hsub_lt hden_pos
    linarith

def wordJetSpread (m k : ℕ) : ℝ :=
  if k = 0 then 2 else 1 + ((m - k : ℕ) : ℝ) / (3 * (m : ℝ))

lemma wordJetSpread_zero (m : ℕ) : wordJetSpread m 0 = 2 := rfl

lemma wordJetSpread_self {m : ℕ} (hm : 0 < m) : wordJetSpread m m = 1 := by
  have hm0 : m ≠ 0 := hm.ne'
  simp [wordJetSpread, hm0]

lemma wordJetSpread_ge_one (m k : ℕ) : 1 ≤ wordJetSpread m k := by
  unfold wordJetSpread
  split_ifs
  · norm_num
  · have : (0 : ℝ) ≤ ((m - k : ℕ) : ℝ) / (3 * (m : ℝ)) := by positivity
    linarith

lemma wordJetSpread_strictAnti {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    wordJetSpread m (k + 1) < wordJetSpread m k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    simp only [wordJetSpread, Nat.zero_add, one_ne_zero, ite_false, ite_true]
    have hsub_le : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have hdiv_lt : ((m - 1 : ℕ) : ℝ) / (3 * (m : ℝ)) < 1 := by
      rw [div_lt_one hden_pos]; linarith
    linarith
  · have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [wordJetSpread, hk0, hk1, ite_false]
    have hsub_lt : ((m - (k + 1) : ℕ) : ℝ) < ((m - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m - (k + 1) < m - k)
    have hdiv_lt := div_lt_div_of_pos_right hsub_lt hden_pos
    linarith

lemma wordJet_cross {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    4 * wordJetSpread m (k + 1) < wordJetKappa m k * wordJetSpread m k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden3 : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    simp only [wordJetKappa, wordJetSpread, Nat.zero_add, one_ne_zero, ite_false, ite_true]
    have hsub_le : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have hdiv_le : ((m - 1 : ℕ) : ℝ) / (3 * (m : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hden3 (by norm_num)]
      linarith
    linarith
  · have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [wordJetKappa, wordJetSpread, hk0, hk1, ite_false]
    let u : ℝ := ((m - k : ℕ) : ℝ)
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    have hu_le : u ≤ m := by dsimp [u]; exact_mod_cast Nat.sub_le m k
    have hsub1 : ((m - (k + 1) : ℕ) : ℝ) = u - 1 := by
      have hnat : (m - (k + 1)) + 1 = m - k := by omega
      have hcast : ((m - (k + 1) : ℕ) : ℝ) + 1 = u := by
        dsimp [u]; exact_mod_cast hnat
      linarith
    rw [hsub1]
    have h6m3 : (0 : ℝ) < 6 * (m : ℝ) ^ 3 := by positivity
    have hpoly : 0 < 6 * (m : ℝ) ^ 3 *
        ((4 - u / (2 * (m : ℝ) ^ 2)) * (1 + u / (3 * (m : ℝ))) -
          4 * (1 + (u - 1) / (3 * (m : ℝ)))) := by
      have hident : 6 * (m : ℝ) ^ 3 *
          ((4 - u / (2 * (m : ℝ) ^ 2)) * (1 + u / (3 * (m : ℝ))) -
            4 * (1 + (u - 1) / (3 * (m : ℝ)))) =
          8 * (m : ℝ) ^ 2 - 3 * u * (m : ℝ) - u ^ 2 := by
        field_simp [hm_pos.ne']
        ring
      rw [hident]
      nlinarith
    by_contra hle
    push Not at hle
    have hnp : 6 * (m : ℝ) ^ 3 *
        ((4 - u / (2 * (m : ℝ) ^ 2)) * (1 + u / (3 * (m : ℝ))) -
          4 * (1 + (u - 1) / (3 * (m : ℝ)))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h6m3.le (by linarith)
    linarith

def wordJetTheta (θ₀ θ : ℝ) (m k : ℕ) : ℝ :=
  θ₀ + (θ - θ₀) * (k : ℝ) / (m : ℝ)

lemma wordJetTheta_zero (θ₀ θ : ℝ) (m : ℕ) : wordJetTheta θ₀ θ m 0 = θ₀ := by
  simp [wordJetTheta]

lemma wordJetTheta_self (θ₀ θ : ℝ) {m : ℕ} (hm : 0 < m) :
    wordJetTheta θ₀ θ m m = θ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold wordJetTheta
  field_simp [hm_ne]
  ring

lemma wordJetTheta_ge {θ₀ θ : ℝ} (hθ : θ₀ ≤ θ) (m k : ℕ) :
    θ₀ ≤ wordJetTheta θ₀ θ m k := by
  unfold wordJetTheta
  have : 0 ≤ (θ - θ₀) * (k : ℝ) / (m : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg k)) (Nat.cast_nonneg m)
  linarith

lemma wordJetTheta_gt {θ₀ θ : ℝ} {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hθ : θ₀ < θ) :
    θ₀ < wordJetTheta θ₀ θ m k := by
  unfold wordJetTheta
  have : 0 < (θ - θ₀) * (k : ℝ) / (m : ℝ) :=
    div_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hk)) (Nat.cast_pos.mpr hm)
  linarith

lemma wordJetTheta_strictMono {θ₀ θ : ℝ} {m : ℕ} (hm : 0 < m) (hθ : θ₀ < θ) (k : ℕ) :
    wordJetTheta θ₀ θ m k < wordJetTheta θ₀ θ m (k + 1) := by
  unfold wordJetTheta
  push_cast
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff : θ₀ + (θ - θ₀) * ((k : ℝ) + 1) / (m : ℝ) -
      (θ₀ + (θ - θ₀) * (k : ℝ) / (m : ℝ)) = (θ - θ₀) / (m : ℝ) := by ring
  have hpos : 0 < (θ - θ₀) / (m : ℝ) := div_pos (by linarith) hm_pos
  linarith

def wordJetAngle (α₀ α : ℝ) (m k : ℕ) : ℝ :=
  α₀ - (α₀ - α) * (k : ℝ) / (m : ℝ)

lemma wordJetAngle_zero (α₀ α : ℝ) (m : ℕ) : wordJetAngle α₀ α m 0 = α₀ := by
  simp [wordJetAngle]

lemma wordJetAngle_self (α₀ α : ℝ) {m : ℕ} (hm : 0 < m) :
    wordJetAngle α₀ α m m = α := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold wordJetAngle
  field_simp [hm_ne]
  ring

lemma wordJetAngle_ge {α₀ α : ℝ} {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (hα : α ≤ α₀) :
    α ≤ wordJetAngle α₀ α m k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hdiv : (α₀ - α) * (k : ℝ) / (m : ℝ) ≤ α₀ - α := by
    rw [div_le_iff₀ hm_pos]
    exact mul_le_mul_of_nonneg_left hk_le (by linarith)
  unfold wordJetAngle
  linarith

lemma wordJetAngle_lt_zero {α₀ α : ℝ} {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hα : α < α₀) :
    wordJetAngle α₀ α m k < α₀ := by
  unfold wordJetAngle
  have : 0 < (α₀ - α) * (k : ℝ) / (m : ℝ) :=
    div_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hk)) (Nat.cast_pos.mpr hm)
  linarith

lemma wordJetAngle_strictAnti {α₀ α : ℝ} {m : ℕ} (hm : 0 < m) (hα : α < α₀) (k : ℕ) :
    wordJetAngle α₀ α m (k + 1) < wordJetAngle α₀ α m k := by
  unfold wordJetAngle
  push_cast
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff : (α₀ - (α₀ - α) * (k : ℝ) / (m : ℝ)) -
      (α₀ - (α₀ - α) * ((k : ℝ) + 1) / (m : ℝ)) = (α₀ - α) / (m : ℝ) := by ring
  have hpos : 0 < (α₀ - α) / (m : ℝ) := div_pos (by linarith) hm_pos
  linarith

def wordJetRoom {a : ℕ} (U₀ U : Set (ComplexSpace a)) (ρ : ℝ) (m k : ℕ) :
    Set (ComplexSpace a) :=
  if k = 0 then U₀
  else if k = m then U
  else {w | Metric.ball w (ρ * (k : ℝ) / (m : ℝ)) ⊆ U₀}

lemma wordJetRoom_zero {a : ℕ} (U₀ U : Set (ComplexSpace a)) (ρ : ℝ) (m : ℕ) :
    wordJetRoom U₀ U ρ m 0 = U₀ := rfl

lemma wordJetRoom_self {a : ℕ} (U₀ U : Set (ComplexSpace a)) (ρ : ℝ) {m : ℕ}
    (hm : 0 < m) :
    wordJetRoom U₀ U ρ m m = U := by
  have hm0 : m ≠ 0 := hm.ne'
  simp [wordJetRoom, hm0]

lemma wordJetRoom_ball_U₀ {a : ℕ} {U₀ U : Set (ComplexSpace a)} {ρ : ℝ}
    (hU : ∀ w ∈ U, Metric.ball w ρ ⊆ U₀) {m k : ℕ} (hk0 : 0 < k)
    {w : ComplexSpace a} (hw : w ∈ wordJetRoom U₀ U ρ m k) :
    Metric.ball w (ρ * (k : ℝ) / (m : ℝ)) ⊆ U₀ := by
  have hk_ne : k ≠ 0 := hk0.ne'
  unfold wordJetRoom at hw
  simp only [hk_ne, ite_false] at hw
  by_cases hkm : k = m
  · subst hkm
    simp only [ite_true] at hw
    have hm_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    have hrad : ρ * (k : ℝ) / (k : ℝ) = ρ := mul_div_cancel_right₀ ρ hm_ne
    rw [hrad]
    exact hU w hw
  · simp only [hkm, ite_false] at hw
    exact hw

lemma wordJetRoom_subset_U₀ {a : ℕ} {U₀ U : Set (ComplexSpace a)} {ρ : ℝ}
    (hρ : 0 < ρ) (hU : ∀ w ∈ U, Metric.ball w ρ ⊆ U₀) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    wordJetRoom U₀ U ρ m k ⊆ U₀ := by
  by_cases hk0 : k = 0
  · subst hk0; exact Subset.rfl
  · intro w hw
    have hrad : 0 < ρ * (k : ℝ) / (m : ℝ) :=
      div_pos (mul_pos hρ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))) (Nat.cast_pos.mpr hm)
    exact wordJetRoom_ball_U₀ hU (Nat.pos_of_ne_zero hk0) hw (Metric.mem_ball_self hrad)

lemma wordJetRoom_step {a : ℕ} {U₀ U : Set (ComplexSpace a)} {ρ : ℝ}
    (hρ : 0 < ρ) (hU : ∀ w ∈ U, Metric.ball w ρ ⊆ U₀) {m k : ℕ} (hk : k < m) :
    ∀ w ∈ wordJetRoom U₀ U ρ m (k + 1),
      Metric.ball w (ρ / (2 * (m : ℝ))) ⊆ wordJetRoom U₀ U ρ m k := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le k) hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  intro w hw w' hw'
  have hball_w : Metric.ball w (ρ * ((k + 1 : ℕ) : ℝ) / (m : ℝ)) ⊆ U₀ :=
    wordJetRoom_ball_U₀ hU (Nat.succ_pos k) hw
  rw [Metric.mem_ball] at hw'
  by_cases hk0 : k = 0
  · subst hk0
    rw [wordJetRoom_zero]
    apply hball_w
    rw [Metric.mem_ball]
    have hlt : ρ / (2 * (m : ℝ)) < ρ * ((0 + 1 : ℕ) : ℝ) / (m : ℝ) := by
      push_cast
      have h1 : ρ / (2 * (m : ℝ)) = (ρ / (m : ℝ)) / 2 := by ring
      have h2 : ρ * 1 / (m : ℝ) = ρ / (m : ℝ) := by ring
      have hpos : 0 < ρ / (m : ℝ) := div_pos hρ hm_pos
      linarith
    exact lt_trans hw' hlt
  · have hkm : k ≠ m := hk.ne
    unfold wordJetRoom
    simp only [hk0, hkm, ite_false]
    intro z hz
    apply hball_w
    rw [Metric.mem_ball] at hz ⊢
    have hsum : ρ * (k : ℝ) / (m : ℝ) + ρ / (2 * (m : ℝ)) <
        ρ * ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
      push_cast
      have hdiff : ρ * ((k : ℝ) + 1) / (m : ℝ) -
          (ρ * (k : ℝ) / (m : ℝ) + ρ / (2 * (m : ℝ))) = ρ / (2 * (m : ℝ)) := by ring
      have hpos : 0 < ρ / (2 * (m : ℝ)) := div_pos hρ (by positivity)
      linarith
    exact lt_trans (lt_of_le_of_lt (dist_triangle z w' w) (add_lt_add hz hw')) hsum

end WordJets

end Hilbert16.AdditiveB
