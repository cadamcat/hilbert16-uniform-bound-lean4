import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogTriangular
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalModels.AdditiveActionCoordinate
/-! # Finite expressions for the actual endpoint action lengths -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointLengthExpression (A : ℝ) (right : Bool) : CallFreeTerminalExpression (a + 3) :=
  if right then
    .mul (.constant (1 - A⁻¹)) (additiveAActionLogOldExpression (additiveAActionOuterExpression C))
  else
    .mul (additiveAActionLogOldExpression (additiveAActionInnerExpression C))
      (.add (.constant (A - 1)) (.mul (.constant (Real.log A))
        (additiveAActionLogOldExpression (additiveAActionDeltaExpression C))))

theorem additiveAEndpointLengthExpression_regular (A : ℝ) (right : Bool) (z : Space (a + 3)) :
    (additiveAEndpointLengthExpression C A right).RegularAt z := by
  have hreg (e : CallFreeTerminalExpression a) (he : ∀ x, e.RegularAt x) :
      (additiveAActionLogOldExpression e).RegularAt z :=
    (liftCallFreeTerminal_regular _ _ _ _).mpr (he _)
  have hq := hreg (additiveAActionInnerExpression C) (terminalLinearExpression_regular _)
  have hQ := hreg (additiveAActionOuterExpression C) (terminalLinearExpression_regular _)
  have hδ := hreg (additiveAActionDeltaExpression C) (terminalLinearExpression_regular _)
  cases right <;> simp [additiveAEndpointLengthExpression, TerminalExpression.RegularAt, hq, hQ, hδ]

/-- Both actual physical endpoint lengths simplify to finite algebraic
expressions in the old independent arguments. The right equality uses
the two original action ties, including the actual middle endpoint.
Source: 10-terminal.tex:319–347,890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointLengthExpression_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAEndpointLengthExpression C A right).eval
      (terminalBranchLift (additiveAActionLogBranch C A) x) = additiveAEndpointActionLength C A right x := by
  have hq := (additiveAAction_admitted C hx.1).1
  have hp := additiveAMiddleCutDomain_endpoints C A hA hx
  have hlo := hq.trans (hp.1.trans hp.2.1)
  have hhi := hq.trans (C.endpoint x hx.1).1
  have hfirst : firstBlockCLM a 3 (terminalBranchLift (additiveAActionLogBranch C A) x) = x := by
    ext j
    exact Fin.append_left _ _ j
  cases right <;> simp only [additiveAEndpointLengthExpression, Bool.false_eq_true, if_false, if_true, TerminalExpression.eval,
    additiveAActionLogOldExpression_eval, hfirst, additiveAActionInnerExpression_eval,
    additiveAActionOuterExpression_eval, additiveAActionDeltaExpression_eval]
  · change _ = additiveAction (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
        (A * (C.layout x).1) - (C.layout x).1
    simp only [additiveAction, mul_div_cancel_right₀ _ hq.ne']
    ring
  · have hmiddle := congrFun (additiveAActionLogBranch_tied C A hA hx) 2
    have houter := (C.endpoint x hx.1).2
    change C.outerEndpoint x + (C.layout x).2.2.1 * (C.layout x).1 *
      Real.log (C.outerEndpoint x / (C.layout x).1) = (C.layout x).2.1 at houter
    change Real.exp (Real.log (additiveAMiddlePhysicalOuter C A x)) +
      (C.layout x).2.2.1 * (C.layout x).1 *
        (Real.log (additiveAMiddlePhysicalOuter C A x) - Real.log (C.layout x).1) -
          (C.layout x).2.1 / A = 0 at hmiddle
    rw [Real.exp_log hlo] at hmiddle
    rw [Real.log_div hhi.ne' hq.ne'] at houter
    change _ = additiveAction (additiveAMiddlePhysicalOuter C A x)
      ((C.layout x).2.2.1 * (C.layout x).1) (C.outerEndpoint x) - additiveAMiddlePhysicalOuter C A x
    rw [additiveAction, Real.log_div hhi.ne' hlo.ne']
    rw [div_eq_mul_inv] at hmiddle
    nlinarith only [houter, hmiddle]

end Hilbert16.RawPackets
