import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.LowPaths
import Hilbert16.AdditiveB.Pending.SegmentTransport
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # The weighted transport kernel on the low part of the polygon -/

noncomputable section

set_option maxHeartbeats 800000

namespace Hilbert16.AdditiveB

open Set
open MeasureTheory intervalIntegral
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma abs_log_sub_log_le {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hu_pos : 0 < u := hm.trans_le hu
  have hv_pos : 0 < v := hm.trans_le hv
  rcases le_total u v with hle | hle
  · have h_abs_log : |Real.log u - Real.log v| = Real.log v - Real.log u := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu_pos hle))]
    have h_abs_sub : |u - v| = v - u := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [h_abs_log, h_abs_sub]
    calc Real.log v - Real.log u = Real.log (v / u) := by rw [Real.log_div hv_pos.ne' hu_pos.ne']
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      _ = (v - u) / u := by rw [sub_div, div_self hu_pos.ne']
      _ ≤ (v - u) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hm hu
  · have h_abs_log : |Real.log u - Real.log v| = Real.log u - Real.log v :=
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hle))
    have h_abs_sub : |u - v| = u - v := abs_of_nonneg (sub_nonneg.mpr hle)
    rw [h_abs_log, h_abs_sub]
    calc Real.log u - Real.log v = Real.log (u / v) := by rw [Real.log_div hu_pos.ne' hv_pos.ne']
      _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      _ = (u - v) / v := by rw [sub_div, div_self hv_pos.ne']
      _ ≤ (u - v) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hm hv

private lemma max_norm_abs_sub_le (W : ℝ) (a b : ℂ) :
    |max ‖a‖ W - max ‖b‖ W| ≤ ‖a - b‖ := by
  have hnorm : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := by
    have h₁ : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
    have h₂ : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
      have h := norm_sub_norm_le b a
      rw [norm_sub_rev] at h
      exact h
    exact abs_le.mpr ⟨by linarith, h₁⟩
  have h₁ : max ‖a‖ W ≤ max ‖b‖ W + |‖a‖ - ‖b‖| := by
    refine max_le ?_ ?_
    · calc ‖a‖ ≤ ‖b‖ + |‖a‖ - ‖b‖| := by linarith [le_abs_self (‖a‖ - ‖b‖)]
        _ ≤ max ‖b‖ W + |‖a‖ - ‖b‖| := by linarith [le_max_left ‖b‖ W]
    · exact le_trans (le_max_right ‖b‖ W) (le_add_of_nonneg_right (abs_nonneg _))
  have h₂ : max ‖b‖ W ≤ max ‖a‖ W + |‖a‖ - ‖b‖| := by
    refine max_le ?_ ?_
    · calc ‖b‖ ≤ ‖a‖ + |‖a‖ - ‖b‖| := by linarith [neg_le_abs (‖a‖ - ‖b‖)]
        _ ≤ max ‖a‖ W + |‖a‖ - ‖b‖| := by linarith [le_max_left ‖a‖ W]
    · exact le_trans (le_max_right ‖a‖ W) (le_add_of_nonneg_right (abs_nonneg _))
  have habs : |max ‖a‖ W - max ‖b‖ W| ≤ |‖a‖ - ‖b‖| := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans hnorm

private lemma rpow_max_ratio_le_exp {W κ : ℝ} (hW : 0 < W) (a b : ℂ) :
    Real.rpow (max ‖a‖ W) κ / Real.rpow (max ‖b‖ W) κ ≤
      Real.exp (|κ| * ‖a - b‖ / W) := by
  set u := max ‖a‖ W
  set v := max ‖b‖ W
  have hu : W ≤ u := by dsimp [u]; exact le_max_right _ _
  have hv : W ≤ v := by dsimp [v]; exact le_max_right _ _
  have hu_pos : 0 < u := hW.trans_le hu
  have hv_pos : 0 < v := hW.trans_le hv
  have hlog := abs_log_sub_log_le hW hu hv
  have hdiff : |u - v| ≤ ‖a - b‖ := by
    dsimp [u, v]
    exact max_norm_abs_sub_le W a b
  have hlog' : |Real.log u - Real.log v| ≤ ‖a - b‖ / W := by
    calc |Real.log u - Real.log v| ≤ |u - v| / W := hlog
      _ ≤ ‖a - b‖ / W := div_le_div_of_nonneg_right hdiff hW.le
  have hprod : κ * (Real.log u - Real.log v) ≤ |κ| * (‖a - b‖ / W) := by
    calc κ * (Real.log u - Real.log v)
        ≤ |κ * (Real.log u - Real.log v)| := le_abs_self _
      _ = |κ| * |Real.log u - Real.log v| := abs_mul _ _
      _ ≤ |κ| * (‖a - b‖ / W) := mul_le_mul_of_nonneg_left hlog' (abs_nonneg _)
  change u ^ κ / v ^ κ ≤ Real.exp (|κ| * ‖a - b‖ / W)
  rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hv_pos, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  convert hprod using 1 <;> ring

private lemma residual_barrier_identity {W κ : ℝ} (hW : 0 < W) {w : ℂ}
    (hw : 0 < ‖w‖) :
    Real.rpow ‖w‖ κ * residualBarrierWeight W κ w =
      Real.rpow (max ‖w‖ W) κ := by
  unfold residualBarrierWeight
  change ‖w‖ ^ κ * (max 1 (W / ‖w‖)) ^ κ = (max ‖w‖ W) ^ κ
  by_cases h : ‖w‖ ≤ W
  · have hdiv : 1 ≤ W / ‖w‖ := (le_div_iff₀ hw).2 (by simpa using h)
    rw [max_eq_right hdiv, max_eq_right h]
    rw [← Real.mul_rpow (norm_nonneg w) (div_nonneg hW.le (norm_nonneg w))]
    congr 1
    field_simp
  · have h' : W ≤ ‖w‖ := le_of_not_ge h
    have hdiv : W / ‖w‖ ≤ 1 := (div_le_iff₀ hw).2 (by simpa using h')
    rw [max_eq_left hdiv, max_eq_left h']
    simp

private lemma integral_exp_decay_le (u : ℝ) :
    ∫ τ in (0 : ℝ)..1, u * Real.exp (u * (τ - 1)) ≤ 1 := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => Real.exp (u * (τ - 1))) (u * Real.exp (u * (τ - 1))) τ := by
    intro τ _
    have hsub : HasDerivAt (fun τ => τ - 1) 1 τ :=
      (hasDerivAt_sub_const_iff 1).mpr (hasDerivAt_id' τ)
    have h1 : HasDerivAt (fun τ => u * (τ - 1)) u τ := by
      simpa using HasDerivAt.const_mul u hsub
    have hexp := HasDerivAt.exp h1
    rw [mul_comm] at hexp
    exact hexp
  have hint : IntervalIntegrable (fun τ => u * Real.exp (u * (τ - 1))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply Continuous.continuousOn
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hFTC]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have h0 : 0 ≤ Real.exp (u * (0 - 1)) := (Real.exp_pos _).le
  linarith

private lemma mul_integral_exp_decay_le {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 ≤ ℓ) :
    ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ℓ * (1 - τ)) ≤ 1 / c := by
  by_cases hℓ0 : ℓ = 0
  · simp [hℓ0, hc.le]
  · have hℓpos : 0 < ℓ := lt_of_le_of_ne hℓ (Ne.symm hℓ0)
    have hrew : (fun τ => Real.exp (-c * ℓ * (1 - τ))) =
        fun τ => Real.exp ((c * ℓ) * (τ - 1)) := by
      ext τ
      congr 1
      ring
    rw [hrew]
    have hu_int : (c * ℓ) * ∫ τ in (0 : ℝ)..1, Real.exp ((c * ℓ) * (τ - 1)) ≤ 1 := by
      have hint : IntervalIntegrable (fun τ : ℝ => Real.exp ((c * ℓ) * (τ - 1))) volume 0 1 := by
        apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        apply Continuous.continuousOn
        fun_prop
      rw [← intervalIntegral.integral_const_mul]
      exact integral_exp_decay_le (c * ℓ)
    rw [le_div_iff₀ hc]
    calc (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp ((c * ℓ) * (τ - 1))) * c
        = (c * ℓ) * ∫ τ in (0 : ℝ)..1, Real.exp ((c * ℓ) * (τ - 1)) := by ring
      _ ≤ 1 := hu_int

private lemma residual_abs_sub_abs_le (x y : ℝ) : |x| - |y| ≤ |x - y| := by
  have htri : |x| ≤ |x - y| + |y| := by
    calc |x| = |(x - y) + y| := by congr 1; ring
      _ ≤ |x - y| + |y| := abs_add_le _ _
  linarith

private lemma residual_vertex_depth_lipschitz (G : AdditiveLateralGeometry) (R : ℝ)
    (a b : ℂ) :
    residualVertexDepth G R b - residualVertexDepth G R a ≤ |b.re - a.re| := by
  unfold residualVertexDepth
  have h := residual_abs_sub_abs_le a.re b.re
  rw [abs_sub_comm] at h
  linarith

private lemma residual_low_region_ne_zero (G : AdditiveLateralGeometry) (upper : Bool)
    (q R : ℝ) (hq : 0 < q) {w : ℂ} (hw : w ∈ residualLowRegion G upper q R) :
    w ≠ 0 := by
  intro hw0
  have hpoly := hw.1
  simp only [additivePolygon, Set.mem_setOf_eq] at hpoly
  rcases hpoly with ⟨_, _, _, hobs⟩
  rw [hw0] at hobs
  simp at hobs
  have hpos := mul_pos G.obstacle_positive hq
  linarith

private lemma residual_abs_chain2 (x y z : ℝ) :
    |x - z| ≤ |x - y| + |y - z| := by
  have h := abs_add_le (x - y) (y - z)
  have heq : x - z = (x - y) + (y - z) := by ring
  rw [← heq] at h
  exact h

private lemma residual_abs_chain3 (x₀ x₁ x₂ x₃ : ℝ) :
    |x₃ - x₀| ≤ |x₁ - x₀| + |x₂ - x₁| + |x₃ - x₂| := by
  calc |x₃ - x₀| ≤ |x₃ - x₂| + |x₂ - x₀| := residual_abs_chain2 x₃ x₂ x₀
    _ ≤ |x₃ - x₂| + (|x₂ - x₁| + |x₁ - x₀|) := by
      nlinarith [residual_abs_chain2 x₂ x₁ x₀]
    _ = |x₁ - x₀| + |x₂ - x₁| + |x₃ - x₂| := by ring

private lemma residual_affine_re_gap (a b : ℂ) (τ : ℝ) (hτ : τ ≤ 1) :
    |b.re - (a + (τ : ℂ) * (b - a)).re| = |(b - a).re| * (1 - τ) := by
  have hre : (a + (τ : ℂ) * (b - a)).re =
      (1 - τ) * a.re + τ * b.re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [show b.re - (a + (τ : ℂ) * (b - a)).re = (1 - τ) * (b - a).re by
    rw [hre]
    simp only [Complex.sub_re]
    ring]
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ)]
  ring

private lemma residual_decay_transfer {δ c rem d₁ d₂ : ℝ}
    (hc : 0 ≤ c) (hrate : c ≤ (19 / 32 : ℝ) * δ)
    (hrem : 0 ≤ rem) (hdepth : d₂ - d₁ ≤ rem) :
    Real.exp (-(19 / 32 : ℝ) * δ * rem) * Real.exp (-c * d₁) ≤
      Real.exp (-c * d₂) := by
  calc Real.exp (-(19 / 32 : ℝ) * δ * rem) * Real.exp (-c * d₁) =
        Real.exp (-(19 / 32 : ℝ) * δ * rem + -c * d₁) := by rw [← Real.exp_add]
    _ ≤ Real.exp (-c * d₂) := by
      apply Real.exp_le_exp.mpr
      have hdepth' := mul_le_mul_of_nonneg_left hdepth hc
      have hrate' := mul_le_mul_of_nonneg_right hrate hrem
      nlinarith [hdepth', hrate']

private theorem residual_low_segment_kernel
    {W K c M : ℝ} {Δ : ℤ} {κ : ℝ} {a b : ℂ}
    (hK : 0 ≤ K) (hW : 0 < W) (hW9 : 9 * K ≤ W)
    (hΔ : Δ ≠ 0) (hκ : |κ| ≤ K * |(Δ : ℝ)|)
    (hc0 : 0 ≤ c) (hc8 : c ≤ 1 / 8) (hM : 0 ≤ M)
    (Z e F : ℂ → ℂ)
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ : ℂ) * (b - a) ≠ 0)
    (hZ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Z (a + (τ : ℂ) * (b - a))‖ ≤ 1 / 4)
    (hZc : ContinuousOn (fun τ : ℝ => Z (a + (τ : ℂ) * (b - a))) (Icc 0 1))
    (hFc : ContinuousOn (fun τ : ℝ => F (a + (τ : ℂ) * (b - a))) (Icc 0 1))
    (hec : ContinuousOn (fun τ : ℝ => e (a + (τ : ℂ) * (b - a))) (Icc 0 1))
    (he : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt e
      (F (a + (τ : ℂ) * (b - a)) - ((Δ : ℂ) * (1 + Z (a + (τ : ℂ) * (b - a))) +
        (κ : ℂ) / (a + (τ : ℂ) * (b - a))) * e (a + (τ : ℂ) * (b - a)))
      (a + (τ : ℂ) * (b - a)))
    (hdir : 0 ≤ (Δ : ℝ) * (b - a).re)
    (hslope : 8 * ‖b - a‖ ≤ 9 * |(b - a).re|)
    (depth : ℂ → ℝ)
    (hforce : ∀ τ ∈ Ioo (0 : ℝ) 1,
      ‖F (a + (τ : ℂ) * (b - a))‖ ≤
        M * residualBarrierWeight W κ (a + (τ : ℂ) * (b - a)) *
          Real.exp (-c * depth (a + (τ : ℂ) * (b - a))))
    (hdepth : ∀ τ ∈ Icc (0 : ℝ) 1,
      depth b - |(b - a).re| * (1 - τ) ≤ depth (a + (τ : ℂ) * (b - a))) :
    ‖e b‖ / residualBarrierWeight W κ b ≤
      Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * |(b - a).re|) *
        (‖e a‖ / residualBarrierWeight W κ a) +
      (12 / 5 : ℝ) * M * Real.exp (-c * depth b) := by
  let d : ℂ := b - a
  let γ : ℝ → ℂ := fun τ => a + (τ : ℂ) * d
  let ℓ : ℝ := |d.re|
  let mPow : ℂ → ℝ := fun z => Real.rpow (max ‖z‖ W) κ
  let wPow : ℂ → ℝ := fun z => Real.rpow ‖z‖ κ
  let barrier : ℂ → ℝ := fun z => residualBarrierWeight W κ z
  let E : ℂ → ℝ := fun z => ‖e z‖ / barrier z
  have hΔabs : 1 ≤ |(Δ : ℝ)| := by
    have h := Int.one_le_abs hΔ
    exact_mod_cast h
  have hWmax (z : ℂ) : 0 < max ‖z‖ W := lt_of_lt_of_le hW (le_max_right _ _)
  have hmPowPos (z : ℂ) : 0 < mPow z := by
    exact Real.rpow_pos_of_pos (hWmax z) κ
  have hbarPos (z : ℂ) : 0 < barrier z := by
    apply Real.rpow_pos_of_pos
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hraw (z : ℂ) (hz : z ≠ 0) :
      wPow z * ‖e z‖ = mPow z * E z := by
    have hid : wPow z * barrier z = mPow z := by
      simpa [wPow, mPow, barrier] using
        (residual_barrier_identity (W := W) (κ := κ) hW (norm_pos_iff.mpr hz))
    have hb := hbarPos z
    dsimp [E]
    calc wPow z * ‖e z‖ = (wPow z * barrier z) * (‖e z‖ / barrier z) := by
          field_simp [hb.ne']
      _ = mPow z * E z := by rw [hid]
  have hKdiv : K / W ≤ 1 / 9 := by
    apply (div_le_iff₀ hW).2
    nlinarith [hW9]
  have hκdiv : |κ| / W ≤ |(Δ : ℝ)| / 9 := by
    calc |κ| / W ≤ (K * |(Δ : ℝ)|) / W := div_le_div_of_nonneg_right hκ hW.le
      _ = (K / W) * |(Δ : ℝ)| := by ring
      _ ≤ (1 / 9) * |(Δ : ℝ)| := mul_le_mul_of_nonneg_right hKdiv (abs_nonneg _)
      _ = |(Δ : ℝ)| / 9 := by ring
  have hΔdiv0 : 0 ≤ |(Δ : ℝ)| / 9 := div_nonneg (abs_nonneg _) (by norm_num)
  have hd : b - a = d := by rfl
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  have hnormSlope : ‖d‖ ≤ (9 / 8 : ℝ) * ℓ := by
    have hs := hslope
    rw [Complex.sub_re] at hs
    dsimp [d, ℓ]
    nlinarith [hs]
  have hdist (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖γ τ - b‖ = (1 - τ) * ‖d‖ := by
    have hsub : b - γ τ = ((1 - τ : ℝ) : ℂ) * d := by
      dsimp [γ, d]
      push_cast
      ring
    calc ‖γ τ - b‖ = ‖b - γ τ‖ := by rw [norm_sub_rev]
      _ = ‖((1 - τ : ℝ) : ℂ) * d‖ := by rw [hsub]
      _ = (1 - τ) * ‖d‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
  have hcost (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      |κ| * ‖γ τ - b‖ / W ≤ |(Δ : ℝ)| * ℓ * (1 - τ) / 8 := by
    have hfac : (1 - τ) * ‖d‖ ≤ (1 - τ) * ((9 / 8 : ℝ) * ℓ) :=
      mul_le_mul_of_nonneg_left hnormSlope (sub_nonneg.mpr hτ.2)
    have hfac0 : 0 ≤ (1 - τ) * ‖d‖ := mul_nonneg (sub_nonneg.mpr hτ.2) (norm_nonneg _)
    calc |κ| * ‖γ τ - b‖ / W = (|κ| / W) * ((1 - τ) * ‖d‖) := by rw [hdist τ hτ]; ring
      _ ≤ (|(Δ : ℝ)| / 9) * ((1 - τ) * ((9 / 8 : ℝ) * ℓ)) :=
        mul_le_mul hκdiv hfac hfac0 hΔdiv0
      _ = |(Δ : ℝ)| * ℓ * (1 - τ) / 8 := by ring
  have hcostStart : |κ| * ‖a - b‖ / W ≤ |(Δ : ℝ)| * ℓ / 8 := by
    have hnormab : ‖a - b‖ = ‖d‖ := by dsimp [d]; rw [norm_sub_rev]
    calc |κ| * ‖a - b‖ / W = (|κ| / W) * ‖d‖ := by rw [hnormab]; ring
      _ ≤ (|(Δ : ℝ)| / 9) * ((9 / 8 : ℝ) * ℓ) :=
        mul_le_mul hκdiv hnormSlope (norm_nonneg _) hΔdiv0
      _ = |(Δ : ℝ)| * ℓ / 8 := by ring
  have hstartRatio : mPow a / mPow b ≤ Real.exp (|(Δ : ℝ)| * ℓ / 8) := by
    have h := rpow_max_ratio_le_exp (W := W) (κ := κ) hW a b
    simpa [mPow, d, ℓ, norm_sub_rev] using h.trans (Real.exp_le_exp.mpr hcostStart)
  have hstartKernel :
      Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * (mPow a / mPow b) ≤
        Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) := by
    calc _ ≤ Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) *
          Real.exp (|(Δ : ℝ)| * ℓ / 8) :=
        mul_le_mul_of_nonneg_left hstartRatio (Real.exp_pos _).le
      _ = Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hline : Continuous γ := by fun_prop
  have hlineNorm : Continuous (fun τ : ℝ => ‖γ τ‖) := continuous_norm.comp hline
  have hnormPow : ContinuousOn (fun τ : ℝ => wPow (γ τ)) (Icc 0 1) := by
    intro τ hτ
    have hne : ‖γ τ‖ ≠ 0 := norm_ne_zero_iff.mpr (h0 τ (by simpa [γ, d] using hτ))
    exact (hlineNorm.continuousAt.rpow_const (Or.inl hne)).continuousWithinAt
  have hFnorm : ContinuousOn (fun τ : ℝ => ‖F (γ τ)‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn (by simpa [γ, d] using hFc)
  let qfun : ℝ → ℝ := fun τ =>
    Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
      (wPow (γ τ) * ‖F (γ τ)‖)
  have hqCont : ContinuousOn qfun (Icc 0 1) := by
    have hExp : Continuous (fun τ : ℝ =>
        Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ))) := by fun_prop
    exact hExp.continuousOn.mul (hnormPow.mul hFnorm)
  have hqInt : IntervalIntegrable qfun volume 0 1 :=
    hqCont.intervalIntegrable_of_Icc zero_le_one
  have hmbPos : 0 < mPow b := hmPowPos b
  have hIntScale : (∫ τ in (0 : ℝ)..1, qfun τ) / mPow b =
      ∫ τ in (0 : ℝ)..1, qfun τ / mPow b := by
    rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
    rfl
  have hfInt : IntervalIntegrable (fun τ => qfun τ / mPow b) volume 0 1 := by
    have h := hqInt.mul_const (mPow b)⁻¹
    convert h using 1
    ext τ
    simp [qfun, div_eq_mul_inv, mul_comm]
  let C : ℝ := M * Real.exp (-c * depth b)
  let gfun : ℝ → ℝ := fun τ => C * Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ))
  have hC0 : 0 ≤ C := mul_nonneg hM (Real.exp_pos _).le
  have hgCont : Continuous gfun := by
    dsimp [gfun, C]
    fun_prop
  have hgInt : IntervalIntegrable gfun volume 0 1 := hgCont.intervalIntegrable 0 1
  have hΔexp : 1 ≤ |(Δ : ℝ)| := hΔabs
  have h19rate : (1 / 8 : ℝ) ≤ (19 / 32 : ℝ) * |(Δ : ℝ)| := by
    nlinarith
  have hpoint (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) : qfun τ / mPow b ≤ gfun τ := by
    have hτcc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
    have hσne : γ τ ≠ 0 := h0 τ (by simpa [γ, d] using hτcc)
    have hσpos : 0 < ‖γ τ‖ := norm_pos_iff.mpr hσne
    have hforce' := hforce τ hτ
    have hrawForce : wPow (γ τ) * ‖F (γ τ)‖ ≤
        M * mPow (γ τ) * Real.exp (-c * depth (γ τ)) := by
      calc wPow (γ τ) * ‖F (γ τ)‖ ≤
          wPow (γ τ) * (M * barrier (γ τ) * Real.exp (-c * depth (γ τ))) :=
            mul_le_mul_of_nonneg_left hforce' (Real.rpow_nonneg (norm_nonneg _) _)
        _ = M * mPow (γ τ) * Real.exp (-c * depth (γ τ)) := by
          have hid : wPow (γ τ) * barrier (γ τ) = mPow (γ τ) := by
            simpa [wPow, mPow, barrier] using
              (residual_barrier_identity (W := W) (κ := κ) hW hσpos)
          calc wPow (γ τ) * (M * barrier (γ τ) * Real.exp (-c * depth (γ τ)))
              = M * (wPow (γ τ) * barrier (γ τ)) * Real.exp (-c * depth (γ τ)) := by ring
            _ = M * mPow (γ τ) * Real.exp (-c * depth (γ τ)) := by rw [hid]
    have hquotForce : (wPow (γ τ) * ‖F (γ τ)‖) / mPow b ≤
        M * (mPow (γ τ) / mPow b) * Real.exp (-c * depth (γ τ)) := by
      apply (div_le_iff₀ hmbPos).2
      calc wPow (γ τ) * ‖F (γ τ)‖ ≤
          M * mPow (γ τ) * Real.exp (-c * depth (γ τ)) := hrawForce
        _ = (M * (mPow (γ τ) / mPow b) * Real.exp (-c * depth (γ τ))) * mPow b := by
          field_simp [hmbPos.ne']
    have hratio := rpow_max_ratio_le_exp (W := W) (κ := κ) hW (γ τ) b
    have hratio' : mPow (γ τ) / mPow b ≤
        Real.exp (|(Δ : ℝ)| * ℓ * (1 - τ) / 8) := by
      have h := hratio.trans (Real.exp_le_exp.mpr (hcost τ hτcc))
      simpa [mPow, γ, d, ℓ] using h
    have hnet :
        Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
          (mPow (γ τ) / mPow b) ≤
        Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) := by
      calc _ ≤ Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
            Real.exp (|(Δ : ℝ)| * ℓ * (1 - τ) / 8) :=
          mul_le_mul_of_nonneg_left hratio' (Real.exp_pos _).le
        _ = Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hdepthExp : Real.exp (-c * depth (γ τ)) ≤
        Real.exp (-c * depth b) * Real.exp (c * (ℓ * (1 - τ))) := by
      calc Real.exp (-c * depth (γ τ)) ≤
          Real.exp (-c * depth b + c * (ℓ * (1 - τ))) := by
            apply Real.exp_le_exp.mpr
            have hdepth' : depth b - ℓ * (1 - τ) ≤ depth (γ τ) := by
              simpa [d, ℓ, γ] using hdepth τ hτcc
            have hdepthMul := mul_le_mul_of_nonneg_left hdepth' hc0
            nlinarith [hdepthMul]
        _ = Real.exp (-c * depth b) * Real.exp (c * (ℓ * (1 - τ))) :=
          Real.exp_add _ _
    have hprog : 0 ≤ ℓ * (1 - τ) := mul_nonneg hℓ0 (sub_nonneg.mpr hτ.2.le)
    have hrate : -(19 / 32 : ℝ) * |(Δ : ℝ)| * (ℓ * (1 - τ)) +
        c * (ℓ * (1 - τ)) ≤ -(15 / 32 : ℝ) * (ℓ * (1 - τ)) := by
      nlinarith [h19rate, hc8, hprog]
    have hcomb :
        Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
          (mPow (γ τ) / mPow b) * Real.exp (-c * depth (γ τ)) ≤
        Real.exp (-c * depth b) *
          Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ)) := by
      calc _ ≤ Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
            Real.exp (-c * depth (γ τ)) :=
          mul_le_mul_of_nonneg_right hnet (Real.exp_pos _).le
        _ ≤ Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
            (Real.exp (-c * depth b) * Real.exp (c * (ℓ * (1 - τ)))) :=
          mul_le_mul_of_nonneg_left hdepthExp (Real.exp_pos _).le
        _ = Real.exp (-c * depth b) *
            Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (ℓ * (1 - τ)) +
              c * (ℓ * (1 - τ))) := by
          calc _ = Real.exp (-c * depth b) *
                (Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
                  Real.exp (c * (ℓ * (1 - τ)))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
        _ ≤ Real.exp (-c * depth b) *
            Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply Real.exp_le_exp.mpr
          convert hrate using 1 <;> ring
    calc qfun τ / mPow b =
          Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
            ((wPow (γ τ) * ‖F (γ τ)‖) / mPow b) := by
              dsimp [qfun]
              ring
      _ ≤ Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
            (M * (mPow (γ τ) / mPow b) * Real.exp (-c * depth (γ τ))) :=
          mul_le_mul_of_nonneg_left hquotForce (Real.exp_pos _).le
      _ = M * (Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ)) *
            (mPow (γ τ) / mPow b) * Real.exp (-c * depth (γ τ))) := by ring
      _ ≤ M * (Real.exp (-c * depth b) *
            Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ))) :=
          mul_le_mul_of_nonneg_left hcomb hM
      _ = gfun τ := by simp [gfun, C]; ring
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hfInt hgInt hpoint
  have hGint : (∫ τ in (0 : ℝ)..1, gfun τ) =
      C * ∫ τ in (0 : ℝ)..1, Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ)) := by
    dsimp [gfun]
    rw [intervalIntegral.integral_const_mul]
  have hexpInt0 : 0 ≤ ∫ τ in (0 : ℝ)..1,
      Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun τ _ => (Real.exp_pos _).le)
  have hlenInt : ‖d‖ * ∫ τ in (0 : ℝ)..1,
      Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ)) ≤ 12 / 5 := by
    calc ‖d‖ * ∫ τ in (0 : ℝ)..1,
          Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ))
        ≤ ((9 / 8 : ℝ) * ℓ) * ∫ τ in (0 : ℝ)..1,
            Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ)) :=
          mul_le_mul_of_nonneg_right hnormSlope hexpInt0
      _ = (9 / 8 : ℝ) *
          (ℓ * ∫ τ in (0 : ℝ)..1,
            Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ))) := by ring
      _ ≤ (9 / 8 : ℝ) * (1 / (15 / 32 : ℝ)) := by
          gcongr
          exact mul_integral_exp_decay_le (by norm_num) hℓ0
      _ = 12 / 5 := by norm_num
  have hforceInt : ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ / mPow b ≤
      (12 / 5 : ℝ) * C := by
    calc ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ / mPow b
        ≤ ‖d‖ * ∫ τ in (0 : ℝ)..1, gfun τ :=
          mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
      _ = C * (‖d‖ * ∫ τ in (0 : ℝ)..1,
          Real.exp (-(15 / 32 : ℝ) * ℓ * (1 - τ))) := by rw [hGint]; ring
      _ ≤ C * (12 / 5 : ℝ) := mul_le_mul_of_nonneg_left hlenInt hC0
      _ = (12 / 5 : ℝ) * C := by ring
  have htrans := residual_segment_transport h0 hZ hZc hFc hec he hdir hslope
  have hscaled : E b ≤
      Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * ((mPow a / mPow b) * E a) +
        ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ / mPow b := by
    have hdiv₀ := (div_le_div_iff_of_pos_right hmbPos).2 htrans
    have hdiv : (wPow b * ‖e b‖) / mPow b ≤
        (Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) *
          (wPow a * ‖e a‖) + ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ) / mPow b := by
      simpa [wPow, d, ℓ, qfun, γ] using hdiv₀
    have haNe : a ≠ 0 := by simpa using h0 0 (by norm_num)
    have hbNe : b ≠ 0 := by simpa [γ, d] using h0 1 (by norm_num)
    have hrawA := hraw a haNe
    have hrawB := hraw b hbNe
    have hscaledEq :
        (Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) *
          (wPow a * ‖e a‖) + ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ) / mPow b =
          Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * ((mPow a / mPow b) * E a) +
            ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ / mPow b := by
      simp only [add_div, mul_div_assoc, hIntScale]
      rw [← mul_div_assoc, hrawA]
      field_simp [hmbPos.ne']
    calc E b = (wPow b * ‖e b‖) / mPow b := by
          rw [hrawB]
          field_simp [hmbPos.ne']
      _ ≤ (Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) *
          (wPow a * ‖e a‖) + ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ) / mPow b := hdiv
      _ = Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * ((mPow a / mPow b) * E a) +
            ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ / mPow b := hscaledEq
  have hEa0 : 0 ≤ E a := div_nonneg (norm_nonneg _) (hbarPos a).le
  have hstartTerm :
      Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * ((mPow a / mPow b) * E a) ≤
        Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * E a := by
    calc _ = (Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) *
          (mPow a / mPow b)) * E a := by ring
      _ ≤ Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * E a :=
        mul_le_mul_of_nonneg_right hstartKernel hEa0
  calc E b ≤
        Real.exp (-(23 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * ((mPow a / mPow b) * E a) +
          ‖d‖ * ∫ τ in (0 : ℝ)..1, qfun τ / mPow b := hscaled
    _ ≤ Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ) * E a +
          (12 / 5 : ℝ) * C := add_le_add hstartTerm hforceInt
    _ = Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * |(b - a).re|) * E a +
          (12 / 5 : ℝ) * M * Real.exp (-c * depth b) := by
        simp [C, ℓ, d]
        ring

/- Proof sketch. Take `W₀ := max 1 (9 * K)` and `J₀ := 64`. Fix `w`; let `p` be the path of
`residual_low_paths` from the start vertex `v` (`ε = -1` if `0 < Δ`, else `ε = 1`; this matches
`residualStartVertex` and gives `0 ≤ Δ Re (p_{k+1} - p_k)`). Points of the polygon satisfy
`‖σ‖ ≥ o q / 2 > 0` (`polygon_arc_facts`-type bound, `o = G.obstacle`), so
`residual_segment_transport` applies on each segment (continuity at the vertex for `k = 0`).
Barrier algebra: with `m σ := max ‖σ‖ W₀`, `‖σ‖ ^ κ / W_κ(σ) = (m σ / W₀) ^ κ`, and
`|log (m b / m a)| ≤ |‖b‖ - ‖a‖| / W₀ ≤ ‖b - a‖ / W₀` (`max · W₀` is 1-Lipschitz, `log` has
Lipschitz constant `1 / W₀` on `[W₀, ∞)`); hence for points `σ` before `σ'` on the path,
`(m σ / m σ') ^ κ ≤ exp (|κ| ℓ / W₀) ≤ exp (|Δ| ℓ / 8)` with `ℓ` the path length between them,
`ℓ ≤ (9/8) |Re (σ' - σ)|` and `|κ| ≤ K |Δ|`, `9 K ≤ W₀`. Combined with the damping
`exp (-(23/32) |Δ| |Re (σ' - σ)|)` the net rate is at least `(19/32) |Δ| ≥ 19/32` per unit of
real progress. Depth: `residualVertexDepth` is 1-Lipschitz in the real part and the real
progress from `v` to `w` is at least the depth of `w`. Start term:
`M₀ W_κ(v) exp (-(19/32) d(w)) ≤ M₀ W_κ(w) exp (-(c d(w)))`; forcing term: chaining the three
segments, `∫ exp (-(19/32) ℓ) M W_κ(σ) exp (-(c d(σ))) |dσ| ≤ M W_κ(w) exp (-(c d(w))) ·
(9/8) / (19/32 - 1/8)` per segment, using `d(σ) ≥ d(w) - |Re (w - σ)|` and `c ≤ 1/8`. -/
/-- The zero-free transport kernel on the low part of the polygon with the barrier weight: a
solution of `e' + (Δ (1 + Z) + κ / w) e = F` with `‖Z‖ ≤ 1/4`, `|κ| ≤ K |Δ|`, bounded at the
decaying vertex and with forcing bounded by `M · W_κ · exp (-(c · depth))`, satisfies the same
weighted bound with a constant independent of `Δ`, `κ`, `q`, `R` and the anchor.
Source: `06-additive.tex:333–347,594–664,696–726`. -/
theorem residual_low_kernel (G : AdditiveLateralGeometry) (K : ℝ) (hK : 0 ≤ K) :
    ∃ W₀ J₀ : ℝ, 1 ≤ W₀ ∧ 0 < J₀ ∧
      ∀ (upper : Bool) (q R : ℝ), G.threshold < q → 4 * q < R →
      ∀ (Δ : ℤ), Δ ≠ 0 → ∀ (κ : ℝ), |κ| ≤ K * |(Δ : ℝ)| →
      ∀ (Z e F : ℂ → ℂ) (M₀ M c : ℝ), 0 ≤ c → c ≤ 1 / 8 →
      ContinuousOn Z (insert (residualStartVertex G R Δ) (residualLowRegion G upper q R)) →
      (∀ w ∈ insert (residualStartVertex G R Δ) (residualLowRegion G upper q R),
        ‖Z w‖ ≤ 1 / 4) →
      ContinuousOn F (insert (residualStartVertex G R Δ) (residualLowRegion G upper q R)) →
      (∀ w ∈ residualLowRegion G upper q R,
        ‖F w‖ ≤ M * residualBarrierWeight W₀ κ w *
          Real.exp (-(c * residualVertexDepth G R w))) →
      ContinuousOn e (insert (residualStartVertex G R Δ) (residualLowRegion G upper q R)) →
      (∀ w ∈ residualLowRegion G upper q R,
        HasDerivAt e (F w - ((Δ : ℂ) * (1 + Z w) + (κ : ℂ) / w) * e w) w) →
      ‖e (residualStartVertex G R Δ)‖ ≤
        M₀ * residualBarrierWeight W₀ κ (residualStartVertex G R Δ) →
      ∀ w ∈ residualLowRegion G upper q R,
        ‖e w‖ ≤ J₀ * (M₀ + M) * residualBarrierWeight W₀ κ w *
          Real.exp (-(c * residualVertexDepth G R w)) := by
  let W₀ : ℝ := max 1 (9 * K)
  let J₀ : ℝ := 64
  have hW₀ : 1 ≤ W₀ := by dsimp [W₀]; exact le_max_left _ _
  have hW₀pos : 0 < W₀ := lt_of_lt_of_le zero_lt_one hW₀
  have hW₀K : 9 * K ≤ W₀ := by dsimp [W₀]; exact le_max_right _ _
  refine ⟨W₀, J₀, hW₀, by norm_num [J₀], ?_⟩
  intro upper q R hq hR Δ hΔ κ hκ Z e F M₀ M c hc0 hc8 hZc hZ hFc hF hec he hstart w hw
  have hqpos : 0 < q := by linarith [G.threshold_large, hq]
  have hRpos : 0 < R := by linarith [hR, hqpos]
  have hfactorpos : 0 < G.factor := by linarith [G.factor_large]
  have hFRpos : 0 < G.factor * R := mul_pos hfactorpos hRpos
  let v : ℂ := residualStartVertex G R Δ
  let depth : ℂ → ℝ := fun z => residualVertexDepth G R z
  let E : ℂ → ℝ := fun z => ‖e z‖ / residualBarrierWeight W₀ κ z
  have hbarPos (z : ℂ) : 0 < residualBarrierWeight W₀ κ z := by
    unfold residualBarrierWeight
    apply Real.rpow_pos_of_pos
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hvertexne : v ≠ 0 := by
    unfold v residualStartVertex
    split_ifs with hΔpos
    · unfold residualLeftVertex
      exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hFRpos))
    · unfold residualRightVertex
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hFRpos)
  have hM₀ : 0 ≤ M₀ := by
    by_contra hM₀'
    have hneg : M₀ < 0 := lt_of_not_ge hM₀'
    have hprod : M₀ * residualBarrierWeight W₀ κ v < 0 :=
      mul_neg_of_neg_of_pos hneg (hbarPos v)
    linarith [hstart, norm_nonneg (e v)]
  have hM : 0 ≤ M := by
    by_contra hM'
    have hneg : M < 0 := lt_of_not_ge hM'
    have hprod : M * residualBarrierWeight W₀ κ w *
        Real.exp (-(c * depth w)) < 0 := by
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hneg (hbarPos w)) (Real.exp_pos _)
    linarith [hF w hw, norm_nonneg (F w)]
  have hEstart : E v ≤ M₀ := by
    simpa [E, mul_comm] using (div_le_iff₀ (hbarPos v)).2 hstart
  let ε : ℝ := if 0 < Δ then -1 else 1
  have hε : ε = -1 ∨ ε = 1 := by
    dsimp [ε]
    split_ifs <;> simp
  obtain ⟨p, hp0, hp3, hpath⟩ := residual_low_paths G upper q R hq hR ε hε w hw
  have hp0Start : p 0 = v := by
    rw [hp0]
    by_cases hΔpos : 0 < Δ
    · simp only [ε, if_pos hΔpos, v, residualStartVertex, if_pos hΔpos, residualLeftVertex]
      push_cast
      ring
    · simp only [ε, if_neg hΔpos, v, residualStartVertex, if_neg hΔpos, residualRightVertex]
      push_cast
      ring
  have hp1low : p 1 ∈ residualLowRegion G upper q R := by
    simpa using (hpath (0 : Fin 3)).1 1 ⟨by norm_num, by norm_num⟩
  have hp2low : p 2 ∈ residualLowRegion G upper q R := by
    simpa using (hpath (1 : Fin 3)).1 1 ⟨by norm_num, by norm_num⟩
  have hp3low : p 3 ∈ residualLowRegion G upper q R := by
    simpa using (hpath (2 : Fin 3)).1 1 ⟨by norm_num, by norm_num⟩
  let segment : Fin 3 → ℝ → ℂ := fun k τ =>
    p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc)
  have hsegLow (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      segment k τ ∈ residualLowRegion G upper q R := by
    simpa [segment] using (hpath k).1 τ hτ
  have hsegMem (k : Fin 3) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      segment k τ ∈ insert v (residualLowRegion G upper q R) := by
    by_cases hτzero : τ = 0
    · subst τ
      fin_cases k
      · simp [segment, hp0Start]
      · simpa [segment] using Set.mem_insert_of_mem v hp1low
      · simpa [segment] using Set.mem_insert_of_mem v hp2low
    · have hτpos : 0 < τ := by
        rcases lt_or_eq_of_le hτ.1 with hlt | heq
        · exact hlt
        · exact False.elim (hτzero heq.symm)
      exact Set.mem_insert_of_mem _ (hsegLow k ⟨hτpos, hτ.2⟩)
  have hsegNonzero (k : Fin 3) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      segment k τ ≠ 0 := by
    have hmem := hsegMem k τ hτ
    simp only [Set.mem_insert_iff] at hmem
    rcases hmem with hEq | hLow
    · rw [hEq]
      exact hvertexne
    · exact residual_low_region_ne_zero G upper q R hqpos hLow
  let L : Fin 3 → ℝ := fun k => |(p k.succ - p k.castSucc).re|
  let A : Fin 3 → ℝ := fun k =>
    Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * L k)
  let T : Fin 3 → ℝ := fun k =>
    (12 / 5 : ℝ) * M * Real.exp (-c * depth (p k.succ))
  have hΔabs : 1 ≤ |(Δ : ℝ)| := by
    have h := Int.one_le_abs hΔ
    exact_mod_cast h
  have hrate : c ≤ (19 / 32 : ℝ) * |(Δ : ℝ)| := by nlinarith [hc8, hΔabs]
  have hkernel (k : Fin 3) :
      E (p k.succ) ≤ A k * E (p k.castSucc) + T k := by
    let a := p k.castSucc
    let b := p k.succ
    have h0seg : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ : ℂ) * (b - a) ≠ 0 := by
      intro τ hτ
      have h := hsegNonzero k τ hτ
      simpa [a, b, segment] using h
    have hZseg : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖Z (a + (τ : ℂ) * (b - a))‖ ≤ 1 / 4 := by
      intro τ hτ
      apply hZ
      simpa [v, a, b, segment] using hsegMem k τ hτ
    have hlineCont : Continuous (segment k) := by
      dsimp [segment]
      fun_prop
    have hZcSeg : ContinuousOn (fun τ : ℝ => Z (a + (τ : ℂ) * (b - a))) (Icc 0 1) := by
      apply hZc.comp hlineCont.continuousOn
      intro τ hτ
      simpa [v, a, b, segment] using hsegMem k τ hτ
    have hFcSeg : ContinuousOn (fun τ : ℝ => F (a + (τ : ℂ) * (b - a))) (Icc 0 1) := by
      apply hFc.comp hlineCont.continuousOn
      intro τ hτ
      simpa [v, a, b, segment] using hsegMem k τ hτ
    have hecSeg : ContinuousOn (fun τ : ℝ => e (a + (τ : ℂ) * (b - a))) (Icc 0 1) := by
      apply hec.comp hlineCont.continuousOn
      intro τ hτ
      simpa [v, a, b, segment] using hsegMem k τ hτ
    have heSeg : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt e
        (F (a + (τ : ℂ) * (b - a)) - ((Δ : ℂ) *
          (1 + Z (a + (τ : ℂ) * (b - a))) + (κ : ℂ) / (a + (τ : ℂ) * (b - a))) *
          e (a + (τ : ℂ) * (b - a))) (a + (τ : ℂ) * (b - a)) := by
      intro τ hτ
      apply he
      exact hsegLow k ⟨hτ.1, hτ.2.le⟩
    have hdir : 0 ≤ (Δ : ℝ) * (b - a).re := by
      have hmove := (hpath k).2.1
      by_cases hΔpos : 0 < Δ
      · have hεval : ε = -1 := by simp [ε, hΔpos]
        rw [hεval] at hmove
        have hΔposR : 0 < (Δ : ℝ) := by exact_mod_cast hΔpos
        have hstep : 0 ≤ (b - a).re := by
          simpa [a, b] using (show 0 ≤ (p k.succ - p k.castSucc).re by nlinarith)
        exact mul_nonneg hΔposR.le hstep
      · have hΔneg : Δ < 0 := by omega
        have hεval : ε = 1 := by simp [ε, hΔpos]
        rw [hεval] at hmove
        have hΔnegR : (Δ : ℝ) < 0 := by exact_mod_cast hΔneg
        have hstep : (b - a).re ≤ 0 := by
          simpa [a, b] using (show (p k.succ - p k.castSucc).re ≤ 0 by nlinarith)
        nlinarith [mul_nonneg (neg_nonneg.mpr hΔnegR.le) (neg_nonneg.mpr hstep)]
    have hslope : 8 * ‖b - a‖ ≤ 9 * |(b - a).re| := by
      simpa [a, b] using (hpath k).2.2
    have hforceSeg : ∀ τ ∈ Ioo (0 : ℝ) 1,
        ‖F (a + (τ : ℂ) * (b - a))‖ ≤
          M * residualBarrierWeight W₀ κ (a + (τ : ℂ) * (b - a)) *
            Real.exp (-c * depth (a + (τ : ℂ) * (b - a))) := by
      intro τ hτ
      simpa [depth] using hF _ (hsegLow k ⟨hτ.1, hτ.2.le⟩)
    have hdepthSeg : ∀ τ ∈ Icc (0 : ℝ) 1,
        depth b - |(b - a).re| * (1 - τ) ≤ depth (a + (τ : ℂ) * (b - a)) := by
      intro τ hτ
      have hgap := residual_affine_re_gap a b τ hτ.2
      have hlip := residual_vertex_depth_lipschitz G R (a + (τ : ℂ) * (b - a)) b
      have hgap' : |b.re - (a + (τ : ℂ) * (b - a)).re| =
          |b.re - a.re| * (1 - τ) := by
        simpa [Complex.sub_re] using hgap
      have hbound : residualVertexDepth G R b -
          |b.re - a.re| * (1 - τ) ≤
            residualVertexDepth G R (a + (τ : ℂ) * (b - a)) := by
        rw [← hgap']
        linarith [hlip]
      simpa [depth] using hbound
    have hlocal := residual_low_segment_kernel
      (W := W₀) (K := K) (c := c) (M := M) (Δ := Δ) (κ := κ) (a := a) (b := b)
      hK hW₀pos hW₀K hΔ hκ hc0 hc8 hM Z e F h0seg hZseg hZcSeg hFcSeg hecSeg
      heSeg hdir hslope depth hforceSeg hdepthSeg
    simpa [E, depth, A, T, L, a, b] using hlocal
  have hL0 : 0 ≤ L 0 := abs_nonneg _
  have hL1 : 0 ≤ L 1 := abs_nonneg _
  have hL2 : 0 ≤ L 2 := abs_nonneg _
  have hremain01 : 0 ≤ L 1 + L 2 := add_nonneg hL1 hL2
  have hremain012 : 0 ≤ L 0 + L 1 + L 2 := by linarith
  have hepsAbs : |ε| = 1 := by
    rcases hε with he | he <;> simp [he]
  have hp0re : (p 0).re = ε * (G.factor * R) := by rw [hp0]; simp
  have hp0abs : |(p 0).re| = G.factor * R := by
    rw [hp0re, abs_mul, hepsAbs, abs_of_pos hFRpos, one_mul]
  have hcoord : |(p 3).re - (p 0).re| ≤ L 0 + L 1 + L 2 := by
    simpa [L] using residual_abs_chain3 (p 0).re (p 1).re (p 2).re (p 3).re
  have hdepthCoord : depth w ≤ |w.re - (p 0).re| := by
    have habs := residual_abs_sub_abs_le (p 0).re w.re
    rw [abs_sub_comm] at habs
    change residualVertexDepth G R w ≤ |w.re - (p 0).re|
    calc residualVertexDepth G R w = G.factor * R - |w.re| := rfl
      _ = |(p 0).re| - |w.re| := by rw [hp0abs]
      _ ≤ |w.re - (p 0).re| := habs
  have hdepthProgress : depth w ≤ L 0 + L 1 + L 2 := by
    calc depth w ≤ |w.re - (p 0).re| := hdepthCoord
      _ = |(p 3).re - (p 0).re| := by rw [hp3]
      _ ≤ L 0 + L 1 + L 2 := hcoord
  have hdepthGap1 : depth w - depth (p 1) ≤ L 1 + L 2 := by
    have hlip := residual_vertex_depth_lipschitz G R (p 1) w
    have hcoords := residual_abs_chain2 (p 3).re (p 2).re (p 1).re
    have hlip' : depth w - depth (p 1) ≤ |w.re - (p 1).re| := by
      simpa [depth] using hlip
    have hcoords' : |w.re - (p 1).re| ≤ L 1 + L 2 := by
      rw [← hp3]
      dsimp [L]
      nlinarith [hcoords]
    exact hlip'.trans hcoords'
  have hdepthGap2 : depth w - depth (p 2) ≤ L 2 := by
    have hlip := residual_vertex_depth_lipschitz G R (p 2) w
    calc depth w - depth (p 2) ≤ |w.re - (p 2).re| := by simpa [depth] using hlip
      _ = |(p 3).re - (p 2).re| := by rw [hp3]
      _ = L 2 := by simp [L]
  let A₀ := A (0 : Fin 3)
  let A₁ := A (1 : Fin 3)
  let A₂ := A (2 : Fin 3)
  let T₀ := T (0 : Fin 3)
  let T₁ := T (1 : Fin 3)
  let T₂ := T (2 : Fin 3)
  have hker0 := hkernel (0 : Fin 3)
  have hker1 := hkernel (1 : Fin 3)
  have hker2 := hkernel (2 : Fin 3)
  have hE2 : E (p 2) ≤ A₁ * (A₀ * E (p 0) + T₀) + T₁ := by
    calc E (p 2) ≤ A₁ * E (p 1) + T₁ := hker1
      _ ≤ A₁ * (A₀ * E (p 0) + T₀) + T₁ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hker0 (Real.exp_pos _).le) le_rfl
  have hE3 : E (p 3) ≤ A₂ * (A₁ * (A₀ * E (p 0) + T₀) + T₁) + T₂ := by
    calc E (p 3) ≤ A₂ * E (p 2) + T₂ := hker2
      _ ≤ A₂ * (A₁ * (A₀ * E (p 0) + T₀) + T₁) + T₂ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hE2 (Real.exp_pos _).le) le_rfl
  have hchain : E (p 3) ≤ A₂ * A₁ * A₀ * E (p 0) +
      (A₂ * A₁ * T₀ + A₂ * T₁ + T₂) := by
    calc E (p 3) ≤ A₂ * (A₁ * (A₀ * E (p 0) + T₀) + T₁) + T₂ := hE3
      _ = A₂ * A₁ * A₀ * E (p 0) + (A₂ * A₁ * T₀ + A₂ * T₁ + T₂) := by ring
  have hAprod (x y : ℝ) :
      Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * x) *
        Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * y) =
      Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (x + y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hA01 : A₁ * A₀ =
      Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 1 + L 0)) := by
    simpa [A₀, A₁, A] using hAprod (L 1) (L 0)
  have hA12 : A₂ * A₁ =
      Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 2 + L 1)) := by
    simpa [A₂, A₁, A] using hAprod (L 2) (L 1)
  have hA012 : A₂ * A₁ * A₀ =
      Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 0 + L 1 + L 2)) := by
    calc A₂ * A₁ * A₀ = A₂ * (A₁ * A₀) := by ring
      _ = Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * L 2) *
          Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 1 + L 0)) := by rw [hA01]
      _ = Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| *
          (L 2 + (L 1 + L 0))) := hAprod _ _
      _ = Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 0 + L 1 + L 2)) := by
        congr 1 <;> ring
  have hEstartP : E (p 0) ≤ M₀ := by simpa [hp0Start] using hEstart
  have hdecStart : A₂ * A₁ * A₀ ≤ Real.exp (-c * depth w) := by
    have h := residual_decay_transfer (δ := |(Δ : ℝ)|) (c := c)
      (rem := L 0 + L 1 + L 2) (d₁ := 0) (d₂ := depth w)
      hc0 hrate hremain012 (by linarith [hdepthProgress])
    simpa [hA012] using h
  have hdecStartExp : Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| *
      (L 0 + L 1 + L 2)) ≤ Real.exp (-c * depth w) := by
    simpa [hA012] using hdecStart
  have hstartTerm : A₂ * A₁ * A₀ * E (p 0) ≤
      M₀ * Real.exp (-c * depth w) := by
    calc A₂ * A₁ * A₀ * E (p 0) =
          Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 0 + L 1 + L 2)) * E (p 0) := by rw [hA012]
      _ ≤ Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 0 + L 1 + L 2)) * M₀ :=
        mul_le_mul_of_nonneg_left hEstartP (Real.exp_pos _).le
      _ ≤ Real.exp (-c * depth w) * M₀ :=
        mul_le_mul_of_nonneg_right hdecStartExp hM₀
      _ = M₀ * Real.exp (-c * depth w) := by ring
  have hdecForce0 : A₂ * A₁ * Real.exp (-c * depth (p 1)) ≤
      Real.exp (-c * depth w) := by
    have h := residual_decay_transfer (δ := |(Δ : ℝ)|) (c := c)
      (rem := L 1 + L 2) (d₁ := depth (p 1)) (d₂ := depth w)
      hc0 hrate hremain01 hdepthGap1
    have hA12' : A₂ * A₁ =
        Real.exp (-(19 / 32 : ℝ) * |(Δ : ℝ)| * (L 1 + L 2)) := by
      simpa [add_comm] using hA12
    simpa [hA12'] using h
  have hforce0 : A₂ * A₁ * T₀ ≤
      (12 / 5 : ℝ) * M * Real.exp (-c * depth w) := by
    dsimp [T₀, T]
    calc A₂ * A₁ * ((12 / 5 : ℝ) * M * Real.exp (-c * depth (p 1))) =
          ((12 / 5 : ℝ) * M) *
            (A₂ * A₁ * Real.exp (-c * depth (p 1))) := by ring
      _ ≤ ((12 / 5 : ℝ) * M) * Real.exp (-c * depth w) :=
        mul_le_mul_of_nonneg_left hdecForce0 (mul_nonneg (by norm_num) hM)
  have hdecForce1 : A₂ * Real.exp (-c * depth (p 2)) ≤
      Real.exp (-c * depth w) := by
    have h := residual_decay_transfer (δ := |(Δ : ℝ)|) (c := c)
      (rem := L 2) (d₁ := depth (p 2)) (d₂ := depth w)
      hc0 hrate hL2 hdepthGap2
    simpa [A₂, A, L] using h
  have hforce1 : A₂ * T₁ ≤
      (12 / 5 : ℝ) * M * Real.exp (-c * depth w) := by
    dsimp [T₁, T]
    calc A₂ * ((12 / 5 : ℝ) * M * Real.exp (-c * depth (p 2))) =
          ((12 / 5 : ℝ) * M) * (A₂ * Real.exp (-c * depth (p 2))) := by ring
      _ ≤ ((12 / 5 : ℝ) * M) * Real.exp (-c * depth w) :=
        mul_le_mul_of_nonneg_left hdecForce1 (mul_nonneg (by norm_num) hM)
  have hforce2 : T₂ = (12 / 5 : ℝ) * M * Real.exp (-c * depth w) := by
    dsimp [T₂, T]
    rw [hp3]
  have hglobal : E w ≤ 64 * (M₀ + M) * Real.exp (-c * depth w) := by
    have hsum := hchain
    have hbound : A₂ * A₁ * A₀ * E (p 0) +
        (A₂ * A₁ * T₀ + A₂ * T₁ + T₂) ≤
        64 * (M₀ + M) * Real.exp (-c * depth w) := by
      rw [hforce2]
      nlinarith [hstartTerm, hforce0, hforce1, hM₀, hM,
        (Real.exp_pos (-c * depth w)).le]
    have hp3E : E (p 3) = E w := by rw [hp3]
    calc E w = E (p 3) := hp3E.symm
      _ ≤ A₂ * A₁ * A₀ * E (p 0) + (A₂ * A₁ * T₀ + A₂ * T₁ + T₂) := hchain
      _ ≤ 64 * (M₀ + M) * Real.exp (-c * depth w) := hbound
  have hglobal' : ‖e w‖ / residualBarrierWeight W₀ κ w ≤
      64 * (M₀ + M) * Real.exp (-c * depth w) := by
    simpa [E] using hglobal
  have hnormBound : ‖e w‖ ≤
      (64 * (M₀ + M) * Real.exp (-c * depth w)) * residualBarrierWeight W₀ κ w :=
    (div_le_iff₀ (hbarPos w)).1 hglobal'
  calc ‖e w‖ ≤
        (64 * (M₀ + M) * Real.exp (-c * depth w)) * residualBarrierWeight W₀ κ w :=
      hnormBound
    _ = J₀ * (M₀ + M) * residualBarrierWeight W₀ κ w *
        Real.exp (-(c * residualVertexDepth G R w)) := by
          simp [J₀, depth]
          ring

end Hilbert16.AdditiveB
