import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControlBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Uniform physical increments of the original action inverse

The logarithmic correction stays small after reanchoring at any original
physical point. Thus a fixed action strip has bounded physical length,
independently of the full clock ratio.
Source: 06-additive.tex:146–168; 10-terminal.tex:530–555,1002–1005.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- Physical distance is uniformly comparable to the action increment on
every original subinterval, including at an infinite outer-clock ratio. -/
theorem original_action_point_increment {x : Space a} (hx : x ∈ K.domain)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    (4 / 5 : ℝ) * (u - s) ≤ additiveBActionPoint C x u - additiveBActionPoint C x s ∧
      additiveBActionPoint C x u - additiveBActionPoint C x s ≤ (4 / 3 : ℝ) * (u - s) := by
  let v := additiveBActionPoint C x s
  let w := additiveBActionPoint C x u
  let δ := (C.layout x).2.2.1 * (C.layout x).1 / v
  have hv : 0 < v := action_point_positive C hx hs
  have hw : 0 < w := action_point_positive C hx (hs.trans hsu)
  have hvw : v ≤ w := original_action_point_mono C hx hs hsu
  have hd : |δ| < 1 / 4 := by
    have hb := stripDelta_bound C hx hs
    have he : stripDelta C x s = δ := by unfold stripDelta δ; dsimp only [v]; field_simp
    rw [he] at hb
    exact hb.trans_lt (C.amplitude_small.trans_le (min_le_right _ _))
  have ha := reanchored_segment_endpoint C hx hs (sub_nonneg.mpr hsu)
  have hsum : s + (u - s) = u := by ring
  rw [hsum] at ha
  change action v δ w = v + (u - s) at ha
  have hratio : 1 ≤ w / v := (le_div_iff₀ hv).mpr (by simpa only [one_mul] using hvw)
  have hlog : 0 ≤ v * Real.log (w / v) := mul_nonneg hv.le (Real.log_nonneg hratio)
  have hlogupper : v * Real.log (w / v) ≤ w - v := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hw hv)) hv.le
    have he : v * (w / v - 1) = w - v := by field_simp <;> ring
    rwa [he] at hh
  have hbalance : (w - v) + δ * (v * Real.log (w / v)) = u - s := by
    unfold action at ha
    nlinarith only [ha]
  have hlow := mul_le_mul_of_nonneg_right (abs_lt.mp hd).1.le hlog
  have hupp := mul_le_mul_of_nonneg_right (abs_lt.mp hd).2.le hlog
  change (4 / 5 : ℝ) * (u - s) ≤ w - v ∧ w - v ≤ (4 / 3 : ℝ) * (u - s)
  constructor <;> nlinarith only [hbalance, hlow, hupp, hlogupper]

/-- An infinite original action length forces the final physical point
to infinity, without requiring a divergent original inner clock. -/
theorem original_action_endpoint_large (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop) :
    Tendsto (fun n => additiveBActionPoint C (x n) (additiveBActionLength C (x n))) atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) (hL.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 5))
  have hb := (original_action_point_bounds C (hx n) (action_length_positive C (hx n)).le).1
  linarith only [hb, (additiveB_admitted_action_ratio C (hx n)).1]

/-- Removing a fixed terminal action strip changes the physical endpoint
by a ratio tending to one. The fixed cut may be chosen after the limits. -/
theorem infinite_ratio_trimmed_point_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop)
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
      additiveBActionPoint C (x n) (additiveBActionLength C (x n))) atTop (𝓝 (1 : ℝ)) := by
  have hp := original_action_endpoint_large C x hx hL
  have hdecay : Tendsto (fun n => ((4 / 3 : ℝ) * T) /
      additiveBActionPoint C (x n) (additiveBActionLength C (x n))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hp
  have hzero : Tendsto (fun n => additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
      additiveBActionPoint C (x n) (additiveBActionLength C (x n)) - 1) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm' ?_ hdecay
    filter_upwards [hL.eventually_ge_atTop T] with n hn
    let L := additiveBActionLength C (x n)
    let p := additiveBActionPoint C (x n) L
    let v := additiveBActionPoint C (x n) (L - T)
    have hpp : 0 < p := action_point_positive C (hx n) (action_length_positive C (hx n)).le
    have hinc := original_action_point_increment C (hx n) (sub_nonneg.mpr hn)
      (show L - T ≤ L by linarith only [hT])
    have hvp : v ≤ p := original_action_point_mono C (hx n) (sub_nonneg.mpr hn)
      (by linarith only [hT])
    change |v / p - 1| ≤ ((4 / 3 : ℝ) * T) / p
    rw [abs_of_nonpos (by exact sub_nonpos.mpr ((div_le_one hpp).mpr hvp))]
    apply (le_div_iff₀ hpp).mpr
    have he : -(v / p - 1) * p = p - v := by field_simp <;> ring
    rw [he]
    change additiveBActionPoint C (x n) L - additiveBActionPoint C (x n) (L - T) ≤ _
    linarith only [hinc.2]
  simpa only [sub_add_cancel, zero_add] using hzero.add_const 1

end Hilbert16.RawPackets.AdditiveBActionNormalization
