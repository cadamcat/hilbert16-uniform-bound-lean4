import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLengthExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Positive profile ratios on the actual endpoint graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointInnerExpression (right : Bool) : CallFreeTerminalExpression (a + 3) :=
  if right then terminalExpCoordinateExpression ((2 : Fin 3).natAdd a)
  else additiveAActionLogOldExpression (additiveAActionInnerExpression C)

theorem additiveAEndpointInnerExpression_regular (right : Bool) (z : Space (a + 3)) :
    (additiveAEndpointInnerExpression C right).RegularAt z := by
  cases right
  · exact (liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _)
  · trivial

theorem additiveAEndpointInnerExpression_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAEndpointInnerExpression C right).eval
      (terminalBranchLift (additiveAActionLogBranch C A) x) = additiveAEndpointInner C A right x := by
  have hq := (additiveAAction_admitted C hx.1).1
  have hp := additiveAMiddleCutDomain_endpoints C A hA hx
  cases right
  · simp [additiveAEndpointInnerExpression, additiveAActionLogOldExpression_eval,
      additiveAActionInnerExpression_eval, terminalBranchLift, firstBlockCLM, additiveAEndpointInner]
  · simp [additiveAEndpointInnerExpression, terminalExpCoordinateExpression_eval, terminalBranchLift,
      additiveAActionLogBranch, additiveAEndpointInner, Real.exp_log (hq.trans (hp.1.trans hp.2.1))]

def additiveAEndpointRatioExpression (A : ℝ) (right : Bool) : CallFreeTerminalExpression (a + 3) :=
  .mul (.add (additiveAEndpointInnerExpression C right) (additiveAEndpointLengthExpression C A right))
    (.inv (additiveAActionLogOldExpression (additiveAActionOuterExpression C)))

theorem additiveAEndpointRatioExpression_regular (A : ℝ) (right : Bool) (z : Space (a + 3))
    (hz : z ∈ additiveAActionLogAmbient C A) :
    (additiveAEndpointRatioExpression C A right).RegularAt z := by
  have hq := (additiveAAction_admitted C hz.1.1).1
  have hQ : 0 < (C.layout (firstBlockCLM a 3 z)).2.1 := by
    have hb : 4 * (C.layout (firstBlockCLM a 3 z)).1 < (C.layout (firstBlockCLM a 3 z)).2.1 :=
      ((C.admitted _).mp hz.1.1).2.1
    linarith only [hb, hq]
  refine ⟨⟨additiveAEndpointInnerExpression_regular C right z,
    additiveAEndpointLengthExpression_regular C A right z⟩,
    (liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _), ?_⟩
  rw [additiveAActionLogOldExpression_eval, additiveAActionOuterExpression_eval]
  exact hQ.ne'

theorem additiveAEndpointRatioExpression_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAEndpointRatioExpression C A right).eval
      (terminalBranchLift (additiveAActionLogBranch C A) x) =
        (additiveAEndpointInner C A right x + additiveAEndpointActionLength C A right x) / (C.layout x).2.1 := by
  change ((additiveAEndpointInnerExpression C right).eval _ +
    (additiveAEndpointLengthExpression C A right).eval _) *
      ((additiveAActionLogOldExpression (additiveAActionOuterExpression C)).eval _)⁻¹ = _
  rw [additiveAEndpointInnerExpression_eval C A hA right hx,
    additiveAEndpointLengthExpression_eval C A hA right hx,
    additiveAActionLogOldExpression_eval, additiveAActionOuterExpression_eval]
  have hfirst : firstBlockCLM a 3 (terminalBranchLift (additiveAActionLogBranch C A) x) = x := by
    ext j
    exact Fin.append_left _ _ j
  rw [hfirst, div_eq_mul_inv]

theorem additiveAEndpointRatioExpression_positive (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    0 < (additiveAEndpointRatioExpression C A right).eval
      (terminalBranchLift (additiveAActionLogBranch C A) x) := by
  rw [additiveAEndpointRatioExpression_eval C A hA right hx]
  have hq := (additiveAAction_admitted C hx.1).1
  have hQ : 0 < (C.layout x).2.1 := by
    have hb : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx.1).2.1
    linarith only [hb, hq]
  exact div_pos (add_pos (hq.trans_le (additiveAEndpoint_interval C A hA right hx).1)
    (additiveAEndpointActionLength_positive C A hA right hx)) hQ

def additiveAEndpointRatioExpressions (A : ℝ) : Fin 2 → CallFreeTerminalExpression (a + 3) :=
  ![additiveAEndpointRatioExpression C A false, additiveAEndpointRatioExpression C A true]

end Hilbert16.RawPackets
