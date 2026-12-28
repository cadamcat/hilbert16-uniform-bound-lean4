import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Physical and action endpoint ratios at an infinite scale ratio

The logarithmic correction is negligible relative to the physical endpoint.
Only its original uniform bound is used; it need not converge.
Source: 06-additive.tex:146–168; 10-terminal.tex:517–555,890–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.PowerAnnuli
open scoped Topology

/-- Any positive original action endpoints have asymptotic physical-to-action
ratio one when their outer-to-inner action ratio diverges. -/
theorem action_endpoint_ratio_tendsto (q Q δ p : ℕ → ℝ)
    (hdata : ∀ᶠ n in atTop, 0 < q n ∧ |δ n| < 1 / 4 ∧ q n ≤ p n ∧
      action (q n) (δ n) (p n) = Q n)
    (hratio : Tendsto (fun n => Q n / q n) atTop atTop) :
    Tendsto (fun n => p n / Q n) atTop (𝓝 (1 : ℝ)) := by
  let y := fun n => p n / q n
  have hy : Tendsto y atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ (hratio.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 5))
    filter_upwards [hdata] with n hn
    have hyone : 1 ≤ y n := (one_le_div hn.1).mpr hn.2.2.1
    have hypos : 0 < y n := zero_lt_one.trans_le hyone
    have hlog := Real.log_nonneg hyone
    have hlogle := Real.log_le_sub_one_of_pos hypos
    have hδ := mul_le_mul_of_nonneg_right (abs_lt.mp hn.2.1).2.le hlog
    have heq : Q n / q n = y n + δ n * Real.log (y n) := by
      rw [← hn.2.2.2]
      dsimp only [action, y]
      field_simp [hn.1.ne']
    rw [heq]
    nlinarith only [hδ, hlogle, hyone]
  have hlog : Tendsto (fun n => Real.log (y n) / y n) atTop (𝓝 (0 : ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hy
  have hsmall : Tendsto (fun n => δ n * (Real.log (y n) / y n)) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm' (a := fun n => (1 / 4 : ℝ) * |Real.log (y n) / y n|)
    · filter_upwards [hdata] with n hn
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hn.2.1.le (abs_nonneg _)
    · simpa only [abs_zero, mul_zero] using hlog.abs.const_mul (1 / 4 : ℝ)
  have hQp : Tendsto (fun n => Q n / p n) atTop (𝓝 (1 : ℝ)) := by
    have hh : Tendsto (fun n => 1 + δ n * (Real.log (y n) / y n)) atTop (𝓝 (1 + 0 : ℝ)) :=
      tendsto_const_nhds.add hsmall
    have hh' : Tendsto (fun n => 1 + δ n * (Real.log (y n) / y n)) atTop (𝓝 (1 : ℝ)) :=
      by simpa only [add_zero] using hh
    apply hh'.congr'
    filter_upwards [hdata] with n hn
    have hp : 0 < p n := hn.1.trans_le hn.2.2.1
    rw [← hn.2.2.2]
    dsimp only [action, y]
    field_simp [hn.1.ne', hp.ne']
    <;> ring
  simpa only [inv_one, inv_div] using hQp.inv₀ one_ne_zero

/-- The same endpoint limit holds directly for the positive action inverse,
without choosing a new certificate or a convergent logarithmic parameter. -/
theorem action_inverse_ratio_tendsto (q Q δ : ℕ → ℝ)
    (hdata : ∀ n, 0 < q n ∧ |δ n| < 1 / 4)
    (hratio : Tendsto (fun n => Q n / q n) atTop atTop) :
    Tendsto (fun n => (q n * boundedActionTime (δ n, (Q n - q n) / q n) 1) / Q n)
      atTop (𝓝 (1 : ℝ)) := by
  apply action_endpoint_ratio_tendsto q Q δ _ ?_ hratio
  filter_upwards [hratio.eventually_ge_atTop 1] with n hn
  have hQ : q n ≤ Q n := (one_le_div (hdata n).1).mp hn
  have hp := additiveB_action_point_spec (q n) (δ n) (Q n - q n)
    (hdata n).1 (hdata n).2 (sub_nonneg.mpr hQ)
  exact ⟨(hdata n).1, (hdata n).2, hp.1, by simpa only [add_sub_cancel] using hp.2⟩

/-- The actual original certificate endpoint has the same asymptotic ratio. -/
theorem original_endpoint_ratio_tendsto
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) :
    Tendsto (fun n => C.outerEndpoint (x n) / (C.layout (x n)).2.1) atTop (𝓝 (1 : ℝ)) := by
  apply action_endpoint_ratio_tendsto (fun n => (C.layout (x n)).1)
    (fun n => (C.layout (x n)).2.1) (fun n => (C.layout (x n)).2.2.1)
    (fun n => C.outerEndpoint (x n)) ?_ hratio
  exact Eventually.of_forall fun n =>
    ⟨(additiveB_admitted_action_ratio C (hx n)).1,
      (additiveB_admitted_action_ratio C (hx n)).2.1,
      (C.endpoint (x n) (hx n)).1.le, (C.endpoint (x n) (hx n)).2⟩

/-- The right multiplicative cut is asymptotic to its new independent
outer action clock, for the same original admitted sequence. -/
theorem multiplicative_right_point_ratio_tendsto
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun n => additiveBActionPoint C (x n)
      (multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) / ((C.layout (x n)).2.1 / c)) atTop (𝓝 (1 : ℝ)) := by
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hnewratio : Tendsto (fun n => ((C.layout (x n)).2.1 / c) /
      (c * (C.layout (x n)).1)) atTop atTop := by
    convert hratio.atTop_div_const (mul_pos hcpos hcpos) using 1
    funext n
    ring
  have hh := action_inverse_ratio_tendsto
    (fun n => c * (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1 / c)
    (fun n => (C.layout (x n)).2.2.1 / c) (fun n => by
      have hm := additiveB_admitted_action_ratio C (hx n)
      refine ⟨mul_pos hcpos hm.1, ?_⟩
      rw [abs_div, abs_of_pos hcpos]
      exact (div_le_self (abs_nonneg _) hc.le).trans_lt hm.2.1) hnewratio
  apply hh.congr'
  filter_upwards [hnewratio.eventually_ge_atTop 1] with n hn
  have hq := mul_pos hcpos (additiveB_admitted_action_ratio C (hx n)).1
  have he := multiplicative_canonical_endpoint C (hx n) c hc ((one_le_div hq).mp hn)
  have he' := he
  simp only [addBEnd, certOuterEndpoint, ← additiveLayout_clock, ← additiveLayout_outer,
    ← additiveLayout_action, multiplicativeArgument, ContinuousLinearEquiv.apply_symm_apply] at he'
  rw [he']

end Hilbert16.RawPackets.AdditiveBActionNormalization
