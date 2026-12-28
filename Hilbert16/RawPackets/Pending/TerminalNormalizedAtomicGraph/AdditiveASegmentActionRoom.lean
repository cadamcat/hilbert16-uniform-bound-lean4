import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionIndependent
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalSegmentField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
/-! # Original working margins for additive action subintervals -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- The SAME original pair of spare radii bounds every physical action
subinterval and both orientations. No new normalized input bound is used.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem additiveASegmentAction_working_room
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
      ∀ x ∈ K.domain, ∀ lo hi : ℝ, (C.layout x).1 ≤ lo → lo < hi → hi ≤ C.outerEndpoint x →
        ∀ s ∈ Icc (0 : ℝ) 1,
          ‖actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
            (additiveASegmentActionParameters C lo hi x, s, fun _ => additiveASegmentActionState C lo hi x s)‖ ≤ ρ ∧
          |additiveASegmentActionState C lo hi x s| ≤ r := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working
  refine ⟨ρ, r, hρ, hρS, hr, hrS, ?_⟩
  intro x hx lo hi hqlo hlohi hhip s hs
  have h := additiveAAction_admitted C hx
  let w := additiveASegmentActionPoint S (C.layout x).1 (C.layout x).2.2.1 lo hi s
  have hp := additiveASegmentActionPoint_mem S _ _ lo hi h.1 h.2.1 hqlo hlohi hs
  have hw : w ∈ Icc (C.layout x).1 (C.outerEndpoint x) := ⟨hqlo.trans hp.1, hp.2.trans hhip⟩
  have hd : 0 < C.outerEndpoint x - (C.layout x).1 := sub_pos.mpr (C.endpoint x hx).1
  let u := (w - (C.layout x).1) / (C.outerEndpoint x - (C.layout x).1)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hw.2 _)⟩
  have he : (C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1) = w := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  have hprofile := (hb x hx u hu).1
  change ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
    ((C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1)) (C.layout x).2.2.2.1‖ ≤ ρ at hprofile
  rw [he] at hprofile
  rw [additiveASegmentActionProfiles_normalized C hx lo hi hqlo hlohi hs]
  exact ⟨hprofile, (hb x hx _ (additiveAPhysicalTime_mem C hx hw)).2⟩

/-- The actual entire normalized subinterval trajectory is admitted to
the full open independent analytic action field, with its original source.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem additiveASegmentActionIndependentDomain_original
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) (lo hi : ℝ)
    (hqlo : (C.layout x).1 ≤ lo) (hlohi : lo < hi) (hhip : hi ≤ C.outerEndpoint x)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (additiveASegmentActionParameters C lo hi x, s, fun _ => additiveASegmentActionState C lo hi x s) ∈
      additiveAActionIndependentDomain S := by
  have h := additiveAAction_admitted C hx
  have hd := additiveASegmentAction_data _ _ lo hi h.1 h.2.1 hqlo hlohi
  have hp := additiveASegmentActionPoint_mem S _ _ lo hi h.1 h.2.1 hqlo hlohi hs
  have hw := And.intro (hqlo.trans hp.1) (hp.2.trans hhip)
  obtain ⟨ρ, r, _, _, _, hrS, hb⟩ := additiveASegmentAction_working_room C working
  have hstate := (hb x hx lo hi hqlo hlohi hhip s hs).2
  have htime : actionTimeArgument (additiveAActionReverse S)
      (additiveASegmentActionParameters C lo hi x, s, fun _ => additiveASegmentActionState C lo hi x s) ∈
        boundedActionProfileDomain := by
    simpa only [actionTimeArgument, additiveASegmentActionParameters, actionControl_parameter,
      Matrix.cons_val_zero, Matrix.cons_val_one] using
      boundedActionProfileDomain_physical _ _ _ hd.2.1 (div_nonneg hd.2.2.le hd.1.le)
        (actionClock_mem (additiveAActionReverse S) hs)
  refine ⟨⟨htime, ?_⟩, hstate.trans_lt hrS⟩
  change complexify (additiveAActionSourceArgument S (actionProfileArgument
    (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveASegmentActionParameters C lo hi x, s, fun _ => additiveASegmentActionState C lo hi x s))) ∈
        S.field.domain
  simp only [additiveAActionSourceArgument, actionProfileArgument, additiveASegmentActionParameters,
    actionOrdinary_parameter]
  change complexify (Fin.append (Fin.append
    (actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveASegmentActionParameters C lo hi x, s, fun _ => additiveASegmentActionState C lo hi x s))
      (fun _ : Fin 1 => additiveASegmentActionState C lo hi x s)) (C.layout x).2.2.2.2.2) ∈ S.field.domain
  rw [additiveASegmentActionProfiles_normalized C hx lo hi hqlo hlohi hs]
  exact additiveA_original_physical_argument_mem C working hx hw _ (hstate.trans_lt hrS)

end Hilbert16.RawPackets
