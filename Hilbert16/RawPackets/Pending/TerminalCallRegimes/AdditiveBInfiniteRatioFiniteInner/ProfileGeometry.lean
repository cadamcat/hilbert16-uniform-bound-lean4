import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.PowerEnvelope
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionBounds
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Endpoint-distance bounds for the original additive profiles

The physical point is comparable to the original action point. Its signed
profile ratios grow at most linearly with distance from their own endpoint,
independently of the full clock ratio.
Source: 06-additive.tex:146–168; 10-terminal.tex:1002–1005.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The original physical action point has two linear bounds for every
nonnegative action distance, without an upper bound on the action ratio. -/
theorem original_action_point_bounds {x : Space a} (hx : x ∈ K.domain)
    {u : ℝ} (hu : 0 ≤ u) :
    (C.layout x).1 + (4 / 5 : ℝ) * u ≤ additiveBActionPoint C x u ∧
      additiveBActionPoint C x u ≤ (C.layout x).1 + (4 / 3 : ℝ) * u := by
  have hm := additiveB_admitted_action_ratio C hx
  let q := (C.layout x).1
  have hq : 0 < q := hm.1
  have h := boundedActionTime_bounds (C.layout x).2.2.1 (u / q) 1 hm.2.1
    (div_nonneg hu hq.le) zero_le_one
  have hid (c : ℝ) : q * (1 + c * (u / q) * 1) = q + c * u := by
    field_simp [hq.ne']
    <;> ring
  constructor
  · have hh := mul_le_mul_of_nonneg_left h.1 hq.le
    rw [hid] at hh
    exact hh
  · have hh := mul_le_mul_of_nonneg_left h.2 hq.le
    rw [hid] at hh
    exact hh

/-- Each positive ratio and its reciprocal have a polynomial envelope in
the distance from the corresponding endpoint. -/
theorem original_profile_ratio_bounds {x : Space a} (hx : x ∈ K.domain)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (additiveBActionLength C x)) :
    let q := (C.layout x).1
    let Q := (C.layout x).2.1
    let v := additiveBActionPoint C x u
    let d := additiveBActionLength C x - u
    (0 < v / q ∧ v / q ≤ 2 + 2 * u ∧ (v / q)⁻¹ ≤ 2 + 2 * u) ∧
      (0 < v / Q ∧ v / Q ≤ 2 + 2 * d ∧ (v / Q)⁻¹ ≤ 2 + 2 * d) := by
  let q := (C.layout x).1
  let Q := (C.layout x).2.1
  let v := additiveBActionPoint C x u
  let d := additiveBActionLength C x - u
  have hqone : 1 < q := C.threshold_large.trans (((C.admitted _).mp hx).1)
  have hq : 0 < q := zero_lt_one.trans hqone
  have hvq : q ≤ v := (additiveB_action_point_spec _ _ u hq
    (additiveB_admitted_action_ratio C hx).2.1 hu.1).1
  have hv : 0 < v := hq.trans_le hvq
  have hQ : 0 < Q := by
    have hh := ((C.admitted _).mp hx).2.1
    change 4 * q < Q at hh
    linarith only [hh, hq]
  have hd : 0 ≤ d := sub_nonneg.mpr hu.2
  have hQeq : Q = q + u + d := by dsimp only [q, Q, d, additiveBActionLength]; ring
  have hb := original_action_point_bounds C hx hu.1
  change q + (4 / 5 : ℝ) * u ≤ v ∧ v ≤ q + (4 / 3 : ℝ) * u at hb
  change (0 < v / q ∧ v / q ≤ 2 + 2 * u ∧ (v / q)⁻¹ ≤ 2 + 2 * u) ∧
    (0 < v / Q ∧ v / Q ≤ 2 + 2 * d ∧ (v / Q)⁻¹ ≤ 2 + 2 * d)
  refine ⟨⟨div_pos hv hq, ?_, ?_⟩, ⟨div_pos hv hQ, ?_, ?_⟩⟩
  · apply (div_le_iff₀ hq).mpr
    nlinarith only [hb.2, hqone, mul_nonneg hu.1 (sub_nonneg.mpr hqone.le)]
  · rw [inv_div]
    have hh : q / v ≤ 1 := (div_le_one hv).mpr hvq
    linarith only [hh, hu.1]
  · apply (div_le_iff₀ hQ).mpr
    nlinarith only [hb.2, hQeq, hd, hq, hQ, mul_nonneg hd hQ.le]
  · rw [inv_div]
    apply (div_le_iff₀ hv).mpr
    have hvone : 1 ≤ v := hqone.le.trans hvq
    nlinarith only [hb.1, hQeq, hq, hd, hvone, mul_nonneg hd (sub_nonneg.mpr hvone)]

end Hilbert16.RawPackets.AdditiveBActionNormalization
