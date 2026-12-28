import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FastField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Uniform forcing for the original additive action state

All slow-profile and state margins come from the old working room.
Source: 10-terminal.tex:521–528,973–1004.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem forcing_admission {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain) :
    let (q, Q, δ, _, e, d, _, η) := C.layout x
    0 < q ∧ 4 * q < Q ∧ |δ| < 1 / 4 ∧ ‖e‖ ≤ C.amplitude ∧
      ‖d‖ ≤ C.amplitude ∧ ‖η - S.parameterCenter‖ < S.parameterRadius := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have hm := (C.admitted x).mp hx
  change C.threshold < (C.layout x).1 ∧ 4 * (C.layout x).1 < (C.layout x).2.1 ∧
    |(C.layout x).2.2.1| < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
    ‖(C.layout x).2.2.2.2.1‖ < C.amplitude ∧ ‖(C.layout x).2.2.2.2.2.1‖ < C.amplitude ∧
    |(C.layout x).2.2.2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
    ‖(C.layout x).2.2.2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack at hm
  simp only [hl] at hm ⊢
  exact ⟨lt_trans zero_lt_one (C.threshold_large.trans hm.1), hm.2.1,
    hm.2.2.1.trans (lt_of_lt_of_le C.amplitude_small (min_le_right _ _)),
    hm.2.2.2.2.1.le, hm.2.2.2.2.2.1.le, hm.2.2.2.2.2.2.2.trans C.parameterSlack_small⟩

/-- The actual old action derivative is bounded by its two fast profiles.
Source: 10-terminal.tex:521–528,973–1004. -/
theorem original_state_forcing {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (hsource : AdditiveBSourceRoom C)
    {x : Space a} (hx : x ∈ K.domain) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (additiveBActionLength C x)) :
    let (q, Q, δ, _, e, d, _, _) := C.layout x
    let v := additiveBActionPoint C x u
    ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < S.profileRadius / 2 →
    ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < S.profileRadius / 2 →
    |deriv (additiveBActionState C x) u| ≤ (2 * (2 * S.field.bound / S.profileRadius)) *
      (‖additiveLeftProfiles S.left S.leftPower q δ v e‖ +
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖) := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl]
  intro hE hH
  have hm := forcing_admission C hx
  have he := C.endpoint x hx
  have hd := additiveB_action_state_derivative C hx hu
  simp only [hl] at hm he hd
  rw [hd.deriv]
  let t := (additiveBActionPoint C x u - q) / (C.outerEndpoint x - q)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [hl] using action_time_mem C hx hu
  have hphysical : q + t * (C.outerEndpoint x - q) = additiveBActionPoint C x u := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ (sub_pos.mpr he.1).ne']
    ring
  obtain ⟨ρ, hρ, hρS, hp⟩ := hsource.1
  have hp' := hp x hx t ht
  simp only [hl] at hp'
  rw [hphysical] at hp'
  have hz : |additiveBActionState C x u - S.stateCenter| < S.stateRadius := by
    simpa only [additiveBActionState, hl] using C.trajectory_room x hx t ht
  have hb := fast_field_value_le S
    (slowProfiles S.slow q Q (additiveBActionPoint C x u) χ)
    (additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e)
    (additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d)
    (additiveBActionState C x u) η (hp'.1.trans_lt hρS) hE hH hz hm.2.2.2.2.2
  let y := Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1
  have hy : 1 ≤ y := Hilbert16.TerminalModels.boundedActionTime_ge_one δ (u / q) 1 hm.2.2.1
    (div_nonneg hu.1 hm.1.le) (by norm_num)
  have hden : 0 < y + δ := by linarith only [hy, (abs_lt.mp hm.2.2.1).1]
  have hc0 : 0 ≤ y / (y + δ) := div_nonneg (by linarith only [hy]) hden.le
  have hc2 : y / (y + δ) ≤ 2 := (div_le_iff₀ hden).mpr (by
    linarith only [hy, (abs_lt.mp hm.2.2.1).1])
  rw [abs_mul, abs_of_nonneg hc0]
  have hconst : 0 ≤ 2 * S.field.bound / S.profileRadius :=
    div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) S.profileRadius_positive.le
  have hmax : max ‖additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e‖
      ‖additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d‖ ≤
      ‖additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e‖ +
      ‖additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc
    _ ≤ 2 * ((2 * S.field.bound / S.profileRadius) *
        (‖additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e‖ ⊔
          ‖additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d‖)) :=
      mul_le_mul hc2 hb (abs_nonneg _) (by norm_num)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmax hconst]

end Hilbert16.RawPackets.AdditiveBActionNormalization
