import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPowerExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite expressions for the actual signed endpoint amplitudes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

def additiveAEndpointOldExpression {a : ℕ} (e : CallFreeTerminalExpression a) :
    CallFreeTerminalExpression ((a + 3) + 2) :=
  additiveAEndpointLiftExpression (additiveAActionLogOldExpression e)

theorem additiveAEndpointOldExpression_regular {a : ℕ} (e : CallFreeTerminalExpression a)
    (he : ∀ x, e.RegularAt x) (z : Space ((a + 3) + 2)) :
    (additiveAEndpointOldExpression e).RegularAt z := by
  apply (liftCallFreeTerminal_regular _ _ _ _).mpr
  apply (liftCallFreeTerminal_regular _ _ _ _).mpr
  exact he _

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAEndpointOldExpression_eval (A : ℝ) (e : CallFreeTerminalExpression a) (x : Space a) :
    (additiveAEndpointOldExpression e).eval (additiveAEndpointGraphLift C A x) = e.eval x := by
  rw [additiveAEndpointOldExpression, additiveAEndpointLiftExpression_eval, additiveAActionLogOldExpression_eval]
  congr 1
  ext j
  exact Fin.append_left _ _ j

def additiveAEndpointAmplitudeExpression (right : Bool) (j : Fin S.slow.count) :
    CallFreeTerminalExpression ((a + 3) + 2) :=
  .mul (additiveAEndpointOldExpression (additiveAActionProfileExpression C j))
    (additiveAEndpointPowerExpression C right j)

theorem additiveAEndpointAmplitudeExpression_regular (A : ℝ) (right : Bool) (j : Fin S.slow.count)
    {z : Space ((a + 3) + 2)} (hz : z ∈ (additiveAEndpointRatioGraph C A).ambient) :
    (additiveAEndpointAmplitudeExpression C right j).RegularAt z :=
  ⟨additiveAEndpointOldExpression_regular _ (terminalLinearExpression_regular _) z,
    additiveAEndpointPowerExpression_regular C A right j hz⟩

/-- Every actual signed reanchored amplitude has a finite expression
on the same endpoint graph, with positivity checked independently in
its ambient domain. Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointAmplitudeExpression_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    (j : Fin S.slow.count) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAEndpointAmplitudeExpression C right j).eval (additiveAEndpointGraphLift C A x) =
      additiveASegmentActionAmplitudes C (additiveAEndpointInner C A right x)
        (additiveAEndpointOuter C A right x) x j := by
  change (additiveAEndpointOldExpression (additiveAActionProfileExpression C j)).eval _ *
    (additiveAEndpointPowerExpression C right j).eval _ = _
  rw [additiveAEndpointOldExpression_eval, additiveAActionProfileExpression_eval,
    additiveAEndpointPowerExpression_eval C A hA right j hx]
  rfl

end Hilbert16.RawPackets
