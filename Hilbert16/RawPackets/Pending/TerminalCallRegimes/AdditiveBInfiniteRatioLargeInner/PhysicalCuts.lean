import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Uniform endpoint control for fixed additive action cuts

A fixed action strip has bounded physical length, independently of the
total action ratio. Its removal therefore preserves the relative final
endpoint when the inner clock diverges.
Source: 06-additive.tex:129–168; 10-terminal.tex:517–533,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

private theorem action_inverse_derivative (q δ u : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => q * boundedActionTime (δ, t / q) 1)
      (boundedActionTime (δ, u / q) 1 / (boundedActionTime (δ, u / q) 1 + δ)) u := by
  have heq (t : ℝ) : boundedActionTime (δ, t / q) 1 =
      boundedActionTime (δ, 1 / q) t := by
    unfold boundedActionTime boundedActionArgument
    congr 2
    ring
  simp_rw [heq]
  have hd := (hasDerivAt_boundedActionTime δ (1 / q) u hδ
    (by nlinarith only [mul_nonneg (one_div_pos.mpr hq).le hu])).const_mul q
  convert hd using 1 <;> field_simp <;> ring

/-- The physical inverse has a uniform increment bound on the entire
nonnegative action ray, without an upper bound on the clock ratio.
Source: 06-additive.tex:146–168; 10-terminal.tex:517–533. -/
theorem additiveB_action_point_increment_bounds (q δ u v : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hu : 0 ≤ u) (huv : u ≤ v) :
    let w := fun t : ℝ => q * boundedActionTime (δ, t / q) 1
    0 ≤ w v - w u ∧ w v - w u ≤ 2 * (v - u) := by
  let w := fun t : ℝ => q * boundedActionTime (δ, t / q) 1
  change 0 ≤ w v - w u ∧ w v - w u ≤ 2 * (v - u)
  rcases eq_or_lt_of_le huv with rfl | huv
  · simp
  have hcont : ContinuousOn w (Icc u v) := by
    intro t ht
    exact (action_inverse_derivative q δ t hq hδ (hu.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope w
    (fun t => boundedActionTime (δ, t / q) 1 / (boundedActionTime (δ, t / q) 1 + δ))
    huv hcont (fun t ht => action_inverse_derivative q δ t hq hδ (hu.trans ht.1.le))
  have hy : 1 ≤ boundedActionTime (δ, t / q) 1 :=
    boundedActionTime_ge_one δ (t / q) 1 hδ
      (div_nonneg (hu.trans ht.1.le) hq.le) zero_le_one
  have hδlo := (abs_lt.mp hδ).1
  have hden : 0 < boundedActionTime (δ, t / q) 1 + δ := by linarith
  have hlo : 0 ≤ boundedActionTime (δ, t / q) 1 /
      (boundedActionTime (δ, t / q) 1 + δ) := div_nonneg (by linarith) hden.le
  have hhi : boundedActionTime (δ, t / q) 1 /
      (boundedActionTime (δ, t / q) 1 + δ) ≤ 2 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  rw [hslope] at hlo hhi
  exact ⟨by simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr huv)).mp hlo,
    (div_le_iff₀ (sub_pos.mpr huv)).mp hhi⟩

/-- Removing any fixed nonnegative action strip preserves the relative
physical final endpoint. The proof needs no finite limiting action ratio
and no convergence of the logarithmic correction.
Source: 10-terminal.tex:517–533,973–1029; 11-counting.tex:724–778. -/
theorem additiveB_trimmed_endpoint_ratio_tendsto
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : ℕ → Space a)
    (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n =>
      additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
        additiveBActionPoint C (x n) (additiveBActionLength C (x n)))
      atTop (𝓝 (1 : ℝ)) := by
  have hlength : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) hq
    have had := (C.admitted _).mp (hx n)
    have hqpos : 0 < (C.layout (x n)).1 :=
      lt_trans zero_lt_one (C.threshold_large.trans had.1)
    have hQ : 4 * (C.layout (x n)).1 < (C.layout (x n)).2.1 := had.2.1
    change (C.layout (x n)).1 ≤ (C.layout (x n)).2.1 - (C.layout (x n)).1
    linarith only [hQ, hqpos]
  have hbound : Tendsto (fun n => 2 * T / (C.layout (x n)).1) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hq))
  have herror : Tendsto (fun n => 1 -
      additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
        additiveBActionPoint C (x n) (additiveBActionLength C (x n)))
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero' ?_ ?_ hbound
    all_goals
      filter_upwards [hlength.eventually_ge_atTop T] with n hn
      have had := (C.admitted _).mp (hx n)
      have hqpos : 0 < (C.layout (x n)).1 :=
        lt_trans zero_lt_one (C.threshold_large.trans had.1)
      have hδ : |(C.layout (x n)).2.2.1| < 1 / 4 :=
        had.2.2.1.trans (C.amplitude_small.trans_le (min_le_right _ _))
      have hb := additiveB_action_point_increment_bounds (C.layout (x n)).1
        (C.layout (x n)).2.2.1 (additiveBActionLength C (x n) - T)
        (additiveBActionLength C (x n)) hqpos hδ (sub_nonneg.mpr hn) (by linarith)
      change 0 ≤ additiveBActionPoint C (x n) (additiveBActionLength C (x n)) -
        additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) ∧
        additiveBActionPoint C (x n) (additiveBActionLength C (x n)) -
        additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) ≤
          2 * (additiveBActionLength C (x n) - (additiveBActionLength C (x n) - T)) at hb
      have hend := (additiveB_action_point_spec (C.layout (x n)).1
        (C.layout (x n)).2.2.1 (additiveBActionLength C (x n)) hqpos hδ
        (hT.trans hn)).1
      change (C.layout (x n)).1 ≤
        additiveBActionPoint C (x n) (additiveBActionLength C (x n)) at hend
      have hpos := hqpos.trans_le hend
      have heq : 1 - additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
          additiveBActionPoint C (x n) (additiveBActionLength C (x n)) =
          (additiveBActionPoint C (x n) (additiveBActionLength C (x n)) -
            additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T)) /
              additiveBActionPoint C (x n) (additiveBActionLength C (x n)) := by
        rw [sub_div, div_self hpos.ne']
      rw [heq]
    · exact div_nonneg hb.1 hpos.le
    · exact (div_le_div_of_nonneg_right (by linarith only [hb.2]) hpos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hqpos hend)
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_zero, sub_sub_cancel] using hone.sub herror

end Hilbert16.RawPackets
