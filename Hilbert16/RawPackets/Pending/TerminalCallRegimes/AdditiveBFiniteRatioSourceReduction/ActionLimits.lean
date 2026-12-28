import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Action controls after a fixed finite cut

Every fixed cut has the same limiting logarithmic correction and action
ratio. The two physical endpoint ratios tend to one.
Source: 10-terminal.tex:530–555; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem bounded_time_tendsto {δ μ : ℕ → ℝ} {δ₀ μ₀ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 δ₀)) (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hδ₀ : |δ₀| < 1 / 4) (hμ₀ : 3 / 4 < 1 + μ₀) :
    Tendsto (fun n => boundedActionTime (δ n, μ n) 1) atTop
      (𝓝 (boundedActionTime (δ₀, μ₀) 1)) := by
  have hdom : ((δ₀, μ₀), (1 : ℝ)) ∈ boundedActionTimeDomain := by
    change |δ₀| < 1 / 4 ∧ 3 / 4 < 1 + μ₀ * 1
    exact ⟨hδ₀, by simpa only [mul_one] using hμ₀⟩
  have hp : Tendsto (fun n => ((δ n, μ n), (1 : ℝ))) atTop (𝓝 ((δ₀, μ₀), (1 : ℝ))) :=
    (hδ.prodMk_nhds hμ).prodMk_nhds tendsto_const_nhds
  have hc : ContinuousAt (fun w : (ℝ × ℝ) × ℝ => boundedActionTime w.1 w.2)
      ((δ₀, μ₀), (1 : ℝ)) := (analyticOnNhd_boundedActionTime _ hdom).continuousAt
  exact hc.tendsto.comp hp

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S) (x : ℕ → Space a)
  (hx : ∀ n, x n ∈ K.domain)
  (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
  {δ₀ ratio : ℝ}
  (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ₀))
  (hδ₀ : |δ₀| < 1 / 4)

include hq in
theorem fixed_cut_div_inner_tendsto (T : ℝ) :
    Tendsto (fun n => T / (C.layout (x n)).1) atTop (𝓝 (0 : ℝ)) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply, Pi.mul_apply] using
    (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hq))

include hq hδ hδ₀ in
theorem cut_height_tendsto (T : ℝ) :
    Tendsto (fun n => boundedActionTime
      ((C.layout (x n)).2.2.1, T / (C.layout (x n)).1) 1) atTop (𝓝 (1 : ℝ)) := by
  simpa only [boundedActionTime_zero _ _ hδ₀] using
    bounded_time_tendsto hδ (fixed_cut_div_inner_tendsto C x hq T) hδ₀ (by norm_num)

theorem action_point_div_inner {v : Space a} (hv : v ∈ K.domain) (u : ℝ) :
    additiveBActionPoint C v u / (C.layout v).1 =
      boundedActionTime ((C.layout v).2.2.1, u / (C.layout v).1) 1 :=
  mul_div_cancel_left₀ _ (additiveB_admitted_action_ratio C hv).1.ne'

include hx hq hδ hδ₀ in
theorem cut_point_ratio_tendsto (T : ℝ) :
    Tendsto (fun n => additiveBActionPoint C (x n) T / (C.layout (x n)).1)
      atTop (𝓝 (1 : ℝ)) := by
  simpa only [action_point_div_inner C (hx _)] using cut_height_tendsto C x hq hδ hδ₀ T

variable (hratio : Tendsto (fun n => additiveBActionLength C (x n) /
  (C.layout (x n)).1) atTop (𝓝 ratio)) (hratio₀ : 0 ≤ ratio)

include hx hq hδ hδ₀ hratio hratio₀ in
/-- Removing a fixed action strip changes the relative physical final
endpoint by a factor tending to one. -/
theorem trimmed_point_ratio_tendsto (T : ℝ) :
    Tendsto (fun n =>
      additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
        additiveBActionPoint C (x n) (additiveBActionLength C (x n)))
      atTop (𝓝 (1 : ℝ)) := by
  have hcut := fixed_cut_div_inner_tendsto C x hq T
  have htrim : Tendsto (fun n => (additiveBActionLength C (x n) - T) /
      (C.layout (x n)).1) atTop (𝓝 ratio) := by
    simpa only [sub_div, sub_zero] using hratio.sub hcut
  have hn := bounded_time_tendsto hδ htrim hδ₀ (by linarith only [hratio₀])
  have hd := bounded_time_tendsto hδ hratio hδ₀ (by linarith only [hratio₀])
  have hy : 0 < boundedActionTime (δ₀, ratio) 1 :=
    zero_lt_one.trans_le (boundedActionTime_ge_one _ _ _ hδ₀ hratio₀ zero_le_one)
  have hlim := hn.div hd hy.ne'
  have heq : (fun n =>
      boundedActionTime ((C.layout (x n)).2.2.1,
        (additiveBActionLength C (x n) - T) / (C.layout (x n)).1) 1 /
      boundedActionTime ((C.layout (x n)).2.2.1,
        additiveBActionLength C (x n) / (C.layout (x n)).1) 1) =ᶠ[atTop]
      (fun n => additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
        additiveBActionPoint C (x n) (additiveBActionLength C (x n))) := by
    apply Eventually.of_forall
    intro n
    exact (mul_div_mul_left _ _ (additiveB_admitted_action_ratio C (hx n)).1.ne').symm
  simpa only [div_self hy.ne'] using hlim.congr' heq

include hx hq hδ hδ₀ hratio in
/-- The ordinary logarithmic and ratio controls have limits independent
of the fixed action cut chosen later from the numerical room. -/
theorem middle_scalar_controls_tendsto (T : ℝ) :
    Tendsto (fun n => (C.layout (x n)).2.2.1 /
      (additiveBActionPoint C (x n) T / (C.layout (x n)).1)) atTop (𝓝 δ₀) ∧
    Tendsto (fun n => (additiveBActionLength C (x n) - 2 * T) /
      additiveBActionPoint C (x n) T) atTop (𝓝 ratio) := by
  have hy := cut_point_ratio_tendsto C x hx hq hδ hδ₀ T
  refine ⟨by simpa only [div_one] using! hδ.div hy one_ne_zero, ?_⟩
  have hnum : Tendsto (fun n => (additiveBActionLength C (x n) - 2 * T) /
      (C.layout (x n)).1) atTop (𝓝 ratio) := by
    simpa only [sub_div, sub_zero] using
      hratio.sub (fixed_cut_div_inner_tendsto C x hq (2 * T))
  have hlim := hnum.div hy one_ne_zero
  have heq : (fun n => ((additiveBActionLength C (x n) - 2 * T) / (C.layout (x n)).1) /
      (additiveBActionPoint C (x n) T / (C.layout (x n)).1)) =ᶠ[atTop]
      (fun n => (additiveBActionLength C (x n) - 2 * T) / additiveBActionPoint C (x n) T) :=
    Eventually.of_forall fun n =>
      div_div_div_cancel_right₀ (additiveB_admitted_action_ratio C (hx n)).1.ne' _ _
  simpa only [div_one] using hlim.congr' heq

end Hilbert16.RawPackets.AdditiveBActionNormalization
