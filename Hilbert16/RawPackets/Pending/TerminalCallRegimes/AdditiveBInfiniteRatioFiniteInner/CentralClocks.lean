import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
/-! # Actual clocks of the central fixed fraction

The old finite inner limit bounds the reanchored inner clock for a fixed
cut. Its outer clock and its affine chamber margin diverge.
Source: 10-terminal.tex:517–533,973–1029; 11-counting.tex:724–750.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- These clock estimates use the actual original action inverse; the
finite bound may depend on the already fixed terminal cut. -/
theorem central_clock_limits {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (ell : ℝ) (hell : 1 < ell)
    (hc : Tendsto (fun n => (C.layout (x n)).1) atTop (𝓝 ell))
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) (T : ℝ) (hT : 0 ≤ T) :
    ∃ B : ℝ, 0 < B ∧
      (∀ᶠ n in atTop,
        (reanchoredLayout C (x n) T (rightStart C (x n) k - T)).1 ≤ B) ∧
      Tendsto (fun n =>
        (reanchoredLayout C (x n) T (rightStart C (x n) k - T)).2.1 -
          4 * (reanchoredLayout C (x n) T (rightStart C (x n) k - T)).1) atTop atTop ∧
      Tendsto (fun n =>
        (reanchoredLayout C (x n) T (rightStart C (x n) k - T)).2.1 /
          (reanchoredLayout C (x n) T (rightStart C (x n) k - T)).1) atTop atTop := by
  let B := ell + 1 + (4 / 3 : ℝ) * T
  have hB : 0 < B := by dsimp only [B]; nlinarith only [hell, hT]
  have hv : ∀ᶠ n in atTop, additiveBActionPoint C (x n) T ≤ B := by
    filter_upwards [hc.eventually (eventually_le_nhds (lt_add_one ell))] with n hn
    have hb := (original_action_point_bounds C (hx n) hT).2
    dsimp only [B]
    linarith only [hn, hb]
  have hL := (additive_infinite_ratio_clock_margins
    (fun n => (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1)
    C.threshold C.threshold_large (fun n => ((C.admitted _).mp (hx n)).1) hr).2.1
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : Tendsto (fun n => rightStart C (x n) k) atTop atTop := hL.atTop_div_const hkp
  refine ⟨B, hB, hv, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hv, hs.eventually_ge_atTop (b + T + 3 * B)] with n hn hsn
    change b ≤ additiveBActionPoint C (x n) T + (rightStart C (x n) k - T) -
      4 * additiveBActionPoint C (x n) T
    linarith only [hn, hsn]
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hv, hs.eventually_ge_atTop (T + max b 0 * B)] with n hn hsn
    have hp := action_point_positive C (hx n) hT
    change b ≤ (additiveBActionPoint C (x n) T + (rightStart C (x n) k - T)) /
      additiveBActionPoint C (x n) T
    apply (le_div_iff₀ hp).mpr
    have hm := mul_le_mul_of_nonneg_left hn (le_max_right b 0)
    have hb := mul_le_mul_of_nonneg_right (le_max_left b 0) hp.le
    linarith only [hm, hb, hsn, hp]

end Hilbert16.RawPackets.AdditiveBActionNormalization
