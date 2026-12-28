import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.PhysicalSegment
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original action-state bounds on physical subintervals

The physical subinterval and its action image have exactly the same
original states. Bounds on the whole original action tube therefore
apply to the physical normalization, including its internal states.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

private theorem original_action_increasing {x : Space a} (hx : x ∈ K.domain) :
    StrictMonoOn (action (C.layout x).1 (C.layout x).2.2.1) (Ici (C.layout x).1) := by
  have hm := additiveB_admitted_action_ratio C hx
  apply strictMonoOn_additiveAction _ _ hm.1
  rw [abs_mul, abs_of_pos hm.1]
  nlinarith only [hm.1, hm.2.1]

/-- The old positive action inverse recovers every original physical
point at or to the right of its initial clock. -/
theorem original_physical_action_inverse {x : Space a} (hx : x ∈ K.domain)
    {w : ℝ} (hw : (C.layout x).1 ≤ w) :
    additiveBActionPoint C x (action (C.layout x).1 (C.layout x).2.2.1 w - (C.layout x).1) = w := by
  have hm := additiveB_admitted_action_ratio C hx
  have hmono := original_action_increasing C hx
  have hzero : action (C.layout x).1 (C.layout x).2.2.1 (C.layout x).1 = (C.layout x).1 := by
    simp only [action, div_self hm.1.ne', Real.log_one, mul_zero, add_zero]
  have hqmem : (C.layout x).1 ∈ Ici (C.layout x).1 := by simp
  have hu : 0 ≤ action (C.layout x).1 (C.layout x).2.2.1 w - (C.layout x).1 := by
    have hle := hmono.monotoneOn hqmem hw hw
    rw [hzero] at hle
    exact sub_nonneg.mpr hle
  have hp := additiveB_action_point_spec _ _ _ hm.1 hm.2.1 hu
  change (C.layout x).1 ≤ additiveBActionPoint C x _ ∧ action (C.layout x).1 (C.layout x).2.2.1
    (additiveBActionPoint C x _) = (C.layout x).1 + _ at hp
  apply hmono.injOn hp.1 hw
  rw [hp.2]
  ring

/-- Every normalized physical time has an original action coordinate in
the same retained action interval, and gives the identical old state. -/
theorem reanchored_physical_state_action {x : Space a} (hx : x ∈ K.domain)
    {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : t ∈ Icc (0 : ℝ) 1) :
    let u := action (C.layout x).1 (C.layout x).2.2.1 (reanchoredPhysicalPoint C x s h t) -
      (C.layout x).1
    u ∈ Icc s (s + h) ∧ additiveBActionState C x u = reanchoredPhysicalState C x s h t := by
  let w := reanchoredPhysicalPoint C x s h t
  let u := action (C.layout x).1 (C.layout x).2.2.1 w - (C.layout x).1
  have hm := additiveB_admitted_action_ratio C hx
  have h₀ := additiveB_action_point_spec _ _ s hm.1 hm.2.1 hs
  have h₁ := additiveB_action_point_spec _ _ (s + h) hm.1 hm.2.1 (add_nonneg hs hh)
  change (C.layout x).1 ≤ additiveBActionPoint C x s ∧
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x s) = (C.layout x).1 + s at h₀
  change (C.layout x).1 ≤ additiveBActionPoint C x (s + h) ∧
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x (s + h)) = (C.layout x).1 + (s + h) at h₁
  have hw := reanchored_physical_point_mem C hx hs hh ht
  have hqw : (C.layout x).1 ≤ w := h₀.1.trans hw.1
  have hmono := original_action_increasing C hx
  have hlow := hmono.monotoneOn h₀.1 hqw hw.1
  have hupp := hmono.monotoneOn hqw h₁.1 hw.2
  change action _ _ (additiveBActionPoint C x s) ≤ action _ _ w at hlow
  change action _ _ w ≤ action _ _ (additiveBActionPoint C x (s + h)) at hupp
  rw [h₀.2] at hlow
  rw [h₁.2] at hupp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change s ≤ u
    dsimp only [u]
    linarith only [hlow]
  · change u ≤ s + h
    dsimp only [u]
    linarith only [hupp]
  · change additiveBActionState C x u = reanchoredPhysicalState C x s h t
    unfold additiveBActionState
    rw [original_physical_action_inverse C hx hqw]
    rfl

/-- A bound on all original action states supplies the full physical
state tube required by the constructed independent additive kernel. -/
theorem reanchored_physical_state_room {x : Space a} (hx : x ∈ K.domain)
    {s h c r : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hstate : ∀ u ∈ Icc s (s + h), |additiveBActionState C x u - c| < r) :
    ∀ t ∈ Icc (0 : ℝ) 1, |reanchoredPhysicalState C x s h t - c| < r := by
  intro t ht
  obtain ⟨hu, he⟩ := reanchored_physical_state_action C hx hs hh ht
  rw [← he]
  exact hstate _ hu

end Hilbert16.RawPackets.AdditiveBActionNormalization
