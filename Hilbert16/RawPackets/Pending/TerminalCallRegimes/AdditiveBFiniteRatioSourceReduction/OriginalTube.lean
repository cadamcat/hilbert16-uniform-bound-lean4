import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original source bounds throughout fixed action strips

The action parameter selects the same original physical point and state.
Its closed profile and state margins are inherited from the original
working room. Source: 10-terminal.tex:521–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

theorem action_point_mem {x : Space a} (hx : x ∈ K.domain) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (additiveBActionLength C x)) :
    additiveBActionPoint C x u ∈ Icc (C.layout x).1 (C.outerEndpoint x) := by
  have hm := additiveB_admitted_action_ratio C hx
  have hp := additiveB_action_point_spec _ _ u hm.1 hm.2.1 hu.1
  change (C.layout x).1 ≤ additiveBActionPoint C x u ∧
    action _ _ (additiveBActionPoint C x u) = (C.layout x).1 + u at hp
  refine ⟨hp.1, ?_⟩
  have he : (C.layout x).1 < C.outerEndpoint x ∧
      action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) = (C.layout x).2.1 :=
    C.endpoint x hx
  have hγ : |(C.layout x).2.2.1 * (C.layout x).1| ≤ (C.layout x).1 / 2 := by
    rw [abs_mul, abs_of_pos hm.1]
    nlinarith only [hm.1, hm.2.1]
  have hmono := strictMonoOn_additiveAction _ _ hm.1 hγ
  by_contra h
  have hh := hmono he.1.le hp.1 (lt_of_not_ge h)
  change action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) <
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x u) at hh
  rw [he.2, hp.2] at hh
  have hu' : u ≤ (C.layout x).2.1 - (C.layout x).1 := hu.2
  linarith only [hh, hu']

theorem action_time_mem {x : Space a} (hx : x ∈ K.domain) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (additiveBActionLength C x)) :
    (additiveBActionPoint C x u - (C.layout x).1) /
      (C.outerEndpoint x - (C.layout x).1) ∈ Icc (0 : ℝ) 1 := by
  have hw := action_point_mem C hx hu
  have hd : 0 < C.outerEndpoint x - (C.layout x).1 := sub_pos.mpr (C.endpoint x hx).1
  exact ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hw.2 _)⟩

/-- One pair of strict margins bounds every original action state and
source profile, including both endpoints of every retained subinterval. -/
theorem working_action_room (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
      ∀ x ∈ K.domain, ∀ u ∈ Icc (0 : ℝ) (additiveBActionLength C x),
        let (q, Q, δ, χ, e, d, _, _) := C.layout x
        let w := additiveBActionPoint C x u
        ‖slowProfiles S.slow q Q w χ‖ ≤ ρ ∧
        ‖additiveLeftProfiles S.left S.leftPower q δ w e‖ ≤ ρ ∧
        ‖additiveRightProfiles S.right S.rightPower q Q δ w d‖ ≤ ρ ∧
        |additiveBActionState C x u - S.stateCenter| ≤ r := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := workingRoom
  refine ⟨ρ, r, hρ, hρS, hr, hrS, ?_⟩
  intro x hx u hu
  let t := (additiveBActionPoint C x u - (C.layout x).1) /
    (C.outerEndpoint x - (C.layout x).1)
  have ht := action_time_mem C hx hu
  have hp : (C.layout x).1 + t * (C.outerEndpoint x - (C.layout x).1) =
      additiveBActionPoint C x u := by
    dsimp only [t]
    have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 :=
      (sub_pos.mpr (C.endpoint x hx).1).ne'
    rw [div_mul_cancel₀ _ hd]
    ring
  have h := hb x hx t ht
  change ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
    ((C.layout x).1 + t * (C.outerEndpoint x - (C.layout x).1)) (C.layout x).2.2.2.1‖ ≤ ρ ∧
    ‖additiveLeftProfiles S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1
      ((C.layout x).1 + t * (C.outerEndpoint x - (C.layout x).1)) (C.layout x).2.2.2.2.1‖ ≤ ρ ∧
    ‖additiveRightProfiles S.right S.rightPower (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1
      ((C.layout x).1 + t * (C.outerEndpoint x - (C.layout x).1)) (C.layout x).2.2.2.2.2.1‖ ≤ ρ ∧
    |K.solution x t - S.stateCenter| ≤ r at h
  simp only [hp] at h
  exact h

end Hilbert16.RawPackets.AdditiveBActionNormalization
