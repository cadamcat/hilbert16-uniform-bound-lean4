import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.InverseRatio
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Finite scalar controls for the two outer additive passages

The multiplicative scale is fixed before any endpoint strip is chosen.
Every later fixed strip preserves both limiting side ratios and the local
logarithmic controls, while both side action lengths diverge.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The limiting left ratio is positive for either sign of the original
logarithmic correction. -/
theorem multiplicative_left_ratio_positive (δ c : ℝ) (hδ : |δ| < 1 / 4) (hc : 1 < c) :
    0 < c - 1 + δ * Real.log c := by
  have hh := multiplicative_left_cut_lower 1 δ c zero_le_one hδ.le hc
  simp only [multiplicativeLeftCut, mul_one] at hh
  have hp : 0 < (3 / 4 : ℝ) * (c - 1) := mul_pos (by norm_num) (sub_pos.mpr hc)
  linarith only [hh, hp]

private theorem divergent_sub_const (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) (T : ℝ) :
    Tendsto (fun n => f n - T) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hf.eventually_ge_atTop (b + T)] with n hn
  linarith only [hn]

/-- Every fixed first strip has the same finite left ratio and logarithmic
limit. Its remaining action length still tends to infinity. -/
theorem multiplicative_left_scalar_limits (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    {δ₀ : ℝ} (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ₀))
    (hδ₀ : |δ₀| < 1 / 4) (c : ℝ) (hc : 1 < c) (T : ℝ) :
    Tendsto (fun n => multiplicativeLeftCut (C.layout (x n)).1
      (C.layout (x n)).2.2.1 c - T) atTop atTop ∧
    Tendsto (fun n => (multiplicativeLeftCut (C.layout (x n)).1
      (C.layout (x n)).2.2.1 c - T) / additiveBActionPoint C (x n) T)
      atTop (𝓝 (c - 1 + δ₀ * Real.log c)) ∧
    Tendsto (fun n => (C.layout (x n)).2.2.1 /
      (additiveBActionPoint C (x n) T / (C.layout (x n)).1)) atTop (𝓝 δ₀) := by
  have hy := cut_point_ratio_tendsto C x hx hq hδ hδ₀ T
  have hcut := fixed_cut_div_inner_tendsto C x hq T
  have hL : Tendsto (fun n => multiplicativeLeftCut (C.layout (x n)).1
      (C.layout (x n)).2.2.1 c) atTop atTop := by
    apply tendsto_atTop_mono (fun n => multiplicative_left_cut_lower _ _ c
      (additiveB_admitted_action_ratio C (hx n)).1.le
      (additiveB_admitted_action_ratio C (hx n)).2.1.le hc)
    exact hq.const_mul_atTop (mul_pos (by norm_num) (sub_pos.mpr hc))
  refine ⟨divergent_sub_const _ hL T, ?_, ?_⟩
  · have hnum : Tendsto (fun n => (multiplicativeLeftCut (C.layout (x n)).1
        (C.layout (x n)).2.2.1 c - T) / (C.layout (x n)).1)
        atTop (𝓝 (c - 1 + δ₀ * Real.log c)) := by
      have hh : Tendsto (fun n => c - 1 + (C.layout (x n)).2.2.1 * Real.log c -
          T / (C.layout (x n)).1) atTop (𝓝 (c - 1 + δ₀ * Real.log c - 0)) :=
        (tendsto_const_nhds.add (hδ.mul_const (Real.log c))).sub hcut
      have hh' : Tendsto (fun n => c - 1 + (C.layout (x n)).2.2.1 * Real.log c -
          T / (C.layout (x n)).1) atTop (𝓝 (c - 1 + δ₀ * Real.log c)) :=
        by simpa only [sub_zero] using hh
      apply hh'.congr'
      exact Eventually.of_forall fun n => by
        unfold multiplicativeLeftCut
        field_simp [(additiveB_admitted_action_ratio C (hx n)).1.ne']
        <;> ring
    have hh := hnum.div hy one_ne_zero
    apply (show Tendsto _ atTop (𝓝 (c - 1 + δ₀ * Real.log c)) from
      by simpa only [div_one] using hh).congr'
    exact Eventually.of_forall fun n =>
      div_div_div_cancel_right₀ (additiveB_admitted_action_ratio C (hx n)).1.ne' _ _
  · simpa only [div_one] using! hδ.div hy one_ne_zero

/-- Every fixed final strip has the same finite right ratio and zero local
logarithmic limit. The right action length still tends to infinity. -/
theorem multiplicative_right_scalar_limits (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) {δ₀ : ℝ}
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ₀))
    (c : ℝ) (hc : 1 < c) (T : ℝ) :
    Tendsto (fun n => additiveBActionLength C (x n) -
      multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c - T) atTop atTop ∧
    Tendsto (fun n => (additiveBActionLength C (x n) - T -
      multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) /
      additiveBActionPoint C (x n) (multiplicativeRightCut (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c)) atTop (𝓝 (c - 1)) ∧
    Tendsto (fun n => (C.layout (x n)).2.2.1 /
      (additiveBActionPoint C (x n) (multiplicativeRightCut (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c) / (C.layout (x n)).1))
      atTop (𝓝 (0 : ℝ)) := by
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hcuts := multiplicative_cut_distances_large C x hx hq hratio c hc
  have hpoint := multiplicative_right_point_ratio_tendsto C x hx hratio c hc
  have hpointQ : Tendsto (fun n => additiveBActionPoint C (x n)
      (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) / (C.layout (x n)).2.1) atTop (𝓝 (1 / c)) := by
    have hh := hpoint.div_const c
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [div_div, div_mul_cancel₀ _ hcpos.ne']
  have hqQ : Tendsto (fun n => (C.layout (x n)).1 / (C.layout (x n)).2.1)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hratio
  have hQ : Tendsto (fun n => (C.layout (x n)).2.1) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) hq
    have hh := (lt_div_iff₀ (additiveB_admitted_action_ratio C (hx n)).1).mp
      (additiveB_admitted_action_ratio C (hx n)).2.2
    linarith only [hh, (additiveB_admitted_action_ratio C (hx n)).1]
  have hTQ := hQ.const_div_atTop T
  have hδq := hδ.mul hqQ
  have hnum : Tendsto (fun n => (additiveBActionLength C (x n) - T -
      multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) / (C.layout (x n)).2.1)
      atTop (𝓝 (1 - 1 / c)) := by
    have hh : Tendsto (fun n => 1 - 1 / c -
        ((C.layout (x n)).2.2.1 * ((C.layout (x n)).1 / (C.layout (x n)).2.1)) * Real.log c -
          T / (C.layout (x n)).2.1) atTop (𝓝 (1 - 1 / c - (δ₀ * 0) * Real.log c - 0)) :=
      ((tendsto_const_nhds.sub tendsto_const_nhds).sub
        (hδq.mul_const (Real.log c))).sub hTQ
    have hh' : Tendsto (fun n => 1 - 1 / c -
        ((C.layout (x n)).2.2.1 * ((C.layout (x n)).1 / (C.layout (x n)).2.1)) * Real.log c -
          T / (C.layout (x n)).2.1) atTop (𝓝 (1 - 1 / c)) := by
      simpa only [mul_zero, zero_mul, sub_zero] using hh
    apply hh'.congr'
    exact Eventually.of_forall fun n => by
      have hp : 0 < (C.layout (x n)).2.1 := by
        have hh := (lt_div_iff₀ (additiveB_admitted_action_ratio C (hx n)).1).mp
          (additiveB_admitted_action_ratio C (hx n)).2.2
        linarith only [hh, (additiveB_admitted_action_ratio C (hx n)).1]
      unfold additiveBActionLength multiplicativeRightCut
      field_simp [hp.ne', hcpos.ne']
      <;> ring
  refine ⟨divergent_sub_const _ hcuts.2.2.2 T, ?_, ?_⟩
  · have hh := hnum.div hpointQ (one_div_ne_zero hcpos.ne')
    have hval : (1 - 1 / c) / (1 / c) = c - 1 := by field_simp <;> ring
    rw [hval] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n =>
      div_div_div_cancel_right₀ (by
        have hh := (lt_div_iff₀ (additiveB_admitted_action_ratio C (hx n)).1).mp
          (additiveB_admitted_action_ratio C (hx n)).2.2
        have hpos : 0 < (C.layout (x n)).2.1 := by
          linarith only [hh, (additiveB_admitted_action_ratio C (hx n)).1]
        exact hpos.ne') _ _
  · have hh := hδq.div hpointQ (one_div_ne_zero hcpos.ne')
    have hh' : Tendsto (fun n => ((C.layout (x n)).2.2.1 *
        ((C.layout (x n)).1 / (C.layout (x n)).2.1)) /
          (additiveBActionPoint C (x n) (multiplicativeRightCut (C.layout (x n)).1
            (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c) / (C.layout (x n)).2.1))
        atTop (𝓝 (0 : ℝ)) := by simpa only [mul_zero, zero_div] using! hh
    apply hh'.congr'
    filter_upwards [hcuts.2.2.1.eventually_ge_atTop 0] with n hn
    have hm := additiveB_admitted_action_ratio C (hx n)
    have hp := action_point_positive C (hx n) hn
    have hQpos : 0 < (C.layout (x n)).2.1 := by
      have hh := (lt_div_iff₀ hm.1).mp hm.2.2
      linarith only [hh, hm.1]
    field_simp [hm.1.ne', hp.ne', hQpos.ne']

end Hilbert16.RawPackets.AdditiveBActionNormalization
