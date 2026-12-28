import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteFractions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Physical points of local additive action segments

The local positive inverse factors the original physical point and retains
the exact implicit speed. Source: 10-terminal.tex:530–540,936–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem actionTime_rescale (δ q u : ℝ) :
    boundedActionTime (δ, u / q) 1 = boundedActionTime (δ, 1 / q) u := by
  unfold boundedActionTime boundedActionArgument
  congr 2
  ring

/-- The physical initial point, rather than the action endpoint, scales
both local controls. -/
theorem physical_point_fraction (q δ s h t : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let w₀ := q * boundedActionTime (δ, s / q) 1
    q * boundedActionTime (δ, (s + h * t) / q) 1 =
      w₀ * boundedActionTime (δ / (w₀ / q), h / w₀) t := by
  have hy := boundedActionTime_ge_one δ (1 / q) s hδ (by positivity) hs
  have hypos : 0 < boundedActionTime (δ, 1 / q) s := lt_of_lt_of_le zero_lt_one hy
  have hid := additiveB_action_fraction_identity δ (1 / q) s h t
    hδ (by positivity) hs hh ht
  dsimp only at hid ⊢
  simp only [actionTime_rescale]
  have hy₀ : q * boundedActionTime (δ, 1 / q) s / q =
      boundedActionTime (δ, 1 / q) s := mul_div_cancel_left₀ _ hq.ne'
  rw [hy₀, hid]
  have hμ : 1 / q * h / boundedActionTime (δ, 1 / q) s =
      h / (q * boundedActionTime (δ, 1 / q) s) := by ring
  rw [hμ, mul_assoc]

/-- The original segment point is the same positive local inverse. -/
theorem action_point_fraction {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let q := (C.layout x).1
    let δ := (C.layout x).2.2.1
    let w₀ := additiveBActionPoint C x s
    additiveBActionPoint C x (s + h * t) =
      w₀ * boundedActionTime (δ / (w₀ / q), h / w₀) t := by
  have had := additiveB_admitted_action_ratio C hx
  exact physical_point_fraction _ _ _ _ _ had.1 had.2.1 hs hh ht

theorem action_point_positive {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    {s : ℝ} (hs : 0 ≤ s) : 0 < additiveBActionPoint C x s := by
  have had := additiveB_admitted_action_ratio C hx
  exact had.1.trans_le (additiveB_action_point_spec _ _ _ had.1 had.2.1 hs).1

/-- Dividing the physical point by its original clock gives the precise
speed factor in the independent normalized field. -/
theorem action_point_speed {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let q := (C.layout x).1
    let δ := (C.layout x).2.2.1
    let w₀ := additiveBActionPoint C x s
    let R := boundedActionTime (δ / (w₀ / q), h / w₀) t
    let y := boundedActionTime (δ, (s + h * t) / q) 1
    y / (y + δ) = R / (R + δ / (w₀ / q)) := by
  have hq := (additiveB_admitted_action_ratio C hx).1
  have hw := action_point_positive C hx hs
  have hid := action_point_fraction C hx hs hh ht
  dsimp only at hid ⊢
  change (C.layout x).1 * _ = _ at hid
  let c := additiveBActionPoint C x s / (C.layout x).1
  let R := boundedActionTime ((C.layout x).2.2.1 / c,
    h / additiveBActionPoint C x s) t
  have hc : c ≠ 0 := div_ne_zero hw.ne' hq.ne'
  have hy : boundedActionTime ((C.layout x).2.2.1,
      (s + h * t) / (C.layout x).1) 1 = c * R := by
    apply (mul_left_cancel₀ hq.ne')
    dsimp only [c, R]
    rw [hid]
    field_simp
  change _ = R / (R + (C.layout x).2.2.1 / c)
  rw [hy]
  rw [show c * R + (C.layout x).2.2.1 = c * (R + (C.layout x).2.2.1 / c) by
    field_simp]
  exact mul_div_mul_left _ _ hc

end Hilbert16.RawPackets.AdditiveBActionNormalization
