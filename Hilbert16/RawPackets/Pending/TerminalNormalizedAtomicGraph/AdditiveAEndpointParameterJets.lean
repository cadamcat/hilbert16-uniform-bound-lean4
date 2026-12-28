import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogDerivativeIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.NestedGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
/-! # Finite old endpoint parameter jets on the actual extended graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointParameterJet (A : ℝ) (right : Bool) (word : List (Fin a))
    (j : Fin (S.ordinaryDimension + S.slow.count + 3)) : CallFreeTerminalExpression ((a + 3) + 2) :=
  terminalNestedGraphJet (additiveAActionLogPartialExpressions C A) (additiveAEndpointRatioExpressions C A)
    word (additiveAEndpointParameterExpressions C A right j)

theorem additiveAEndpointParameterJet_regular (A : ℝ) (right : Bool) (word : List (Fin a))
    (j : Fin (S.ordinaryDimension + S.slow.count + 3)) {z : Space ((a + 3) + 2)}
    (hz : z ∈ (additiveAEndpointRatioGraph C A).ambient) :
    (additiveAEndpointParameterJet C A right word j).RegularAt z :=
  terminalNestedGraphJet_regular _ _ word _ z
    (fun i k => additiveAActionLogPartialExpressions_regular C A i _ hz.1.1 k)
    (additiveAEndpointRatioExpressions_regular C A _ hz.1.1)
    (additiveAEndpointParameterExpressions_regular C A right hz j)

/-- Every old independent endpoint-parameter derivative is represented
on the same positive-ratio graph, including all terms from both implicit
action endpoints and both newly adjoined ratios.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAEndpointParameterJet_eval (A : ℝ) (hA : 1 < A) (right : Bool) (word : List (Fin a))
    (j : Fin (S.ordinaryDimension + S.slow.count + 3)) {x : Space a}
    (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAEndpointParameterJet C A right word j).eval (additiveAEndpointGraphLift C A x) =
      independentJet word (fun y => additiveAEndpointActionParameters C A right y j) x := by
  have hgraph (y : Space a) (hy : y ∈ additiveAMiddleCutDomain C A) :=
    ((additiveAActionLogGraph C A hA).tied y hy).1
  have h := terminalNestedGraphJet_eval (additiveAActionLogBranch C A)
    (additiveAActionLogPartialExpressions C A) (additiveAEndpointRatioExpressions C A) word
    (additiveAEndpointParameterExpressions C A right j) (additiveAMiddleCutDomain C A)
    (additiveAMiddleCutDomain_open C A) (additiveAActionLogBranch_analytic C A hA)
    (fun y hy i k => additiveAActionLogPartialExpressions_regular C A i _ (hgraph y hy) k)
    (fun y hy i k => congrFun (additiveAActionLogPartialExpressions_derivative C A hA i hy) k)
    (fun y hy => additiveAEndpointRatioExpressions_regular C A _ (hgraph y hy))
    (fun y hy => additiveAEndpointParameterExpressions_regular C A right
      (additiveAEndpointRatioGraph_actual_tied C A hA hy).1 j) x hx
  refine h.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
  exact Filter.Eventually.mono ((additiveAMiddleCutDomain_open C A).mem_nhds hx) fun y hy =>
    congrFun (additiveAEndpointParameterExpressions_eval C A hA right hy) j

end Hilbert16.RawPackets
