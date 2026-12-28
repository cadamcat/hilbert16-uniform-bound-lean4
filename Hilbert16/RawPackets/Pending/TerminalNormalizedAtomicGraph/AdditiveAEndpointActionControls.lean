import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionIndependent
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.BoundedActionField
/-! # Actual endpoint states and retained independent action data -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAPhysicalState_boundary {x : Space a} (hx : x ∈ K.domain) :
    additiveAPhysicalState C x (C.layout x).1 =
        (if S.sign = -1 then K.input x else K.transfer x) ∧
      additiveAPhysicalState C x (C.outerEndpoint x) =
        (if S.sign = -1 then K.transfer x else K.input x) := by
  have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr (C.endpoint x hx).1).ne'
  rcases S.sign_choice with h | h <;>
    simp only [additiveAPhysicalState, additiveAPhysicalTime, h, ite_true,
      show (1 : ℝ) ≠ -1 by norm_num, ite_false, sub_self, zero_div,
      div_self hd, K.solution_initial x hx, ← K.transfer_identity x hx] <;> trivial

/-- The normalized endpoint pieces retain the actual old input/output
and the actual middle states, in both orientations. These are identities
throughout the open independent old cut domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointActionState_endpoints (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    additiveAEndpointActionState C A right x 0 =
        (if right then (if S.sign = -1 then additiveAMiddleOutput C A x else K.input x)
          else (if S.sign = -1 then K.input x else additiveAMiddleOutput C A x)) ∧
      additiveAEndpointActionState C A right x 1 =
        (if right then (if S.sign = -1 then K.transfer x else additiveAMiddleInput C A x)
          else (if S.sign = -1 then additiveAMiddleInput C A x else K.transfer x)) := by
  have hp := additiveAEndpoint_interval C A hA right hx
  have he := additiveASegmentActionState_endpoints C hx.1 _ _ hp.1 hp.2.1
  have hb := additiveAPhysicalState_boundary C hx.1
  change additiveASegmentActionState C (additiveAEndpointInner C A right x)
    (additiveAEndpointOuter C A right x) x 0 = _ ∧
      additiveASegmentActionState C (additiveAEndpointInner C A right x)
        (additiveAEndpointOuter C A right x) x 1 = _
  cases right <;> rcases S.sign_choice with h | h <;>
    simpa only [additiveAEndpointInner, additiveAEndpointOuter, Bool.false_eq_true, ite_false, ite_true,
      additiveAMiddleInput, additiveAMiddleOutput, h, show (1 : ℝ) ≠ -1 by norm_num,
      hb.1, hb.2] using he

/-- One original working room supplies both actual endpoint action
families for every fixed cut, with finite ratios, independent analytic
arguments, actual ODEs, exact boundary states and spare state/profile room. -/
def AdditiveAEndpointActionControls : Prop :=
  ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
    ∀ A : ℝ, 8 ≤ A →
      (∀ right : Bool, AnalyticOnNhd ℝ (additiveAEndpointActionParameters C A right)
        (additiveAMiddleCutDomain C A)) ∧
      ∀ x ∈ additiveAMiddleCutDomain C A, ∀ right : Bool,
        (0 < additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1
          (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) /
            additiveAEndpointInner C A right x ∧
          additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1
            (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) /
              additiveAEndpointInner C A right x ≤ 5 * A) ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt (additiveAEndpointActionState C A right x)
            (additiveAActionIndependentField S
              (additiveAEndpointActionParameters C A right x, s, fun _ => additiveAEndpointActionState C A right x s) 0) s ∧
          (additiveAEndpointActionParameters C A right x, s, fun _ => additiveAEndpointActionState C A right x s) ∈
            additiveAActionIndependentDomain S ∧
          ‖actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
            (additiveAEndpointActionParameters C A right x, s, fun _ => additiveAEndpointActionState C A right x s)‖ ≤ ρ ∧
          |additiveAEndpointActionState C A right x s| ≤ r) ∧
        additiveAEndpointActionState C A right x 0 =
          (if right then (if S.sign = -1 then additiveAMiddleOutput C A x else K.input x)
            else (if S.sign = -1 then K.input x else additiveAMiddleOutput C A x)) ∧
        additiveAEndpointActionState C A right x 1 =
          (if right then (if S.sign = -1 then K.transfer x else additiveAMiddleInput C A x)
            else (if S.sign = -1 then additiveAMiddleInput C A x else K.transfer x))

/-- The original admitted primitive internally supplies endpoint action
normalizations; no endpoint flow, state bound or new source is assumed.
Source: 10-terminal.tex:319–347,890–945,973–1029;
11-counting.tex:724–778. -/
theorem additiveA_endpoint_action_controls
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom) :
    AdditiveAEndpointActionControls C := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := additiveASegmentAction_working_room C working
  refine ⟨ρ, r, hρ, hρS, hr, hrS, ?_⟩
  intro A hA
  have hAone : 1 < A := by linarith only [hA]
  refine ⟨fun right => additiveAEndpointActionParameters_analytic C A hAone right, ?_⟩
  intro x hx right
  have hp := additiveAEndpoint_interval C A hAone right hx
  refine ⟨additiveAEndpoint_action_ratio_bound C A hA right hx, ?_,
    additiveAEndpointActionState_endpoints C A hAone right hx⟩
  intro s hs
  exact ⟨additiveASegmentActionState_derivative C hx.1 _ _ hp.1 hp.2.1 hp.2.2 hs,
    additiveASegmentActionIndependentDomain_original C working hx.1 _ _ hp.1 hp.2.1 hp.2.2 hs,
    hb x hx.1 _ _ hp.1 hp.2.1 hp.2.2 s hs⟩

end Hilbert16.RawPackets
