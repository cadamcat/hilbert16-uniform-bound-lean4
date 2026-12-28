import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionPhysicalField
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original endpoints and strict working room in damped action time -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAActionTime_endpoints {x : Space a} (hx : x ∈ K.domain) :
    additiveAActionTime C x 0 = 0 ∧ additiveAActionTime C x 1 = 1 := by
  have h := additiveAAction_admitted C hx
  have he : (C.layout x).1 < C.outerEndpoint x := (C.endpoint x hx).1
  have hspan : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr he).ne'
  have hδ : (C.layout x).2.2.1 * (C.layout x).1 / (C.layout x).1 =
      (C.layout x).2.2.1 := mul_div_cancel_right₀ _ h.1.ne'
  have hzero : (C.layout x).1 * boundedActionTime
      ((C.layout x).2.2.1, additiveAActionLength C x / (C.layout x).1) 0 = (C.layout x).1 := by
    simp only [boundedActionTime, boundedActionArgument, mul_zero, add_zero,
      boundedActionCoordinate_one _ h.2.1, mul_one]
  have hfinal := additiveAActionPoint_final C hx
  rcases S.sign_choice with hsign | hsign <;>
    simp [additiveAActionTime, additiveAActionPoint, actionPhysicalClock, additiveAActionReverse,
      actionClock, hsign, hδ, hzero, hfinal, hspan, show (1 : ℝ) ≠ -1 by norm_num]

/-- The normalized trajectory has precisely the old input and old output;
neither is replaced by an arbitrary solution of a normalized equation. -/
theorem additiveAActionState_endpoints {x : Space a} (hx : x ∈ K.domain) :
    additiveAActionState C x 0 = K.input x ∧ additiveAActionState C x 1 = K.transfer x := by
  have h := additiveAActionTime_endpoints C hx
  simp only [additiveAActionState, h.1, h.2]
  exact ⟨K.solution_initial x hx, (K.transfer_identity x hx).symm⟩

theorem additiveAActionProfiles_original {x : Space a} (hx : x ∈ K.domain) (s z : ℝ) :
    actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveAActionParameters C x, s, fun _ => z) =
      slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
        (additiveAActionPoint C x s) (C.layout x).2.2.2.1 := by
  have h := additiveAAction_admitted C hx
  have hp := actionProfiles_physical (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
    (C.layout x).2.2.2.2.2 (C.layout x).2.2.2.1 (C.layout x).1
    ((C.layout x).2.2.1 * (C.layout x).1) (additiveAActionLength C x) s z h.1 h.2.2.le
  rw [mul_div_cancel_right₀ _ h.1.ne', additiveAActionProfiles_physical] at hp
  exact hp

/-- One pair of original spare radii controls all action times, for both
orientations. The profile and state estimates use their actual original
points and do not impose any new relation on independent arguments.
Source: 10-terminal.tex:333–347,973–1029. -/
theorem additiveAAction_working_room
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
      ∀ x ∈ K.domain, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
          (additiveAActionParameters C x, s, fun _ => additiveAActionState C x s)‖ ≤ ρ ∧
        |additiveAActionState C x s| ≤ r := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working
  refine ⟨ρ, r, hρ, hρS, hr, hrS, ?_⟩
  intro x hx s hs
  have hw := additiveAActionPoint_mem C hx hs
  have he : (C.layout x).1 < C.outerEndpoint x := (C.endpoint x hx).1
  have hd : 0 < C.outerEndpoint x - (C.layout x).1 := sub_pos.mpr he
  let u := (additiveAActionPoint C x s - (C.layout x).1) /
    (C.outerEndpoint x - (C.layout x).1)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hw.2 _)⟩
  have hpoint : (C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1) =
      additiveAActionPoint C x s := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  have hprofile := (hb x hx u hu).1
  change ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
    ((C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1)) (C.layout x).2.2.2.1‖ ≤ ρ at hprofile
  rw [hpoint] at hprofile
  rw [additiveAActionProfiles_original C hx]
  exact ⟨hprofile, (hb x hx _ (additiveAActionTime_mem C hx hs)).2⟩

end Hilbert16.RawPackets
