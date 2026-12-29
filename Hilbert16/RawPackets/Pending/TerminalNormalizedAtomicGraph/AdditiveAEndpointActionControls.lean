import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionAnalytic
/-! # Actual endpoint states and retained independent action data -/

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

end Hilbert16.RawPackets
