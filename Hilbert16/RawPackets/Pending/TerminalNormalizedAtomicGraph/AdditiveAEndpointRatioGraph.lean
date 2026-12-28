import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
/-! # The two positive endpoint ratios on the same actual action graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAEndpointRatioExpressions_regular (A : ℝ) (z : Space (a + 3))
    (hz : z ∈ additiveAActionLogAmbient C A) :
    ∀ j, (additiveAEndpointRatioExpressions C A j).RegularAt z := by
  intro j
  fin_cases j <;> exact additiveAEndpointRatioExpression_regular C A _ z hz

def additiveAEndpointRatioGraph (A : ℝ) : RegularGraph (a + 3) 2 :=
  terminalPositiveExplicitGraph (additiveAActionLogAmbient C A) (additiveAActionLogAmbient_open C A)
    (additiveAEndpointRatioExpressions C A) (additiveAEndpointRatioExpressions_regular C A)

def additiveAEndpointGraphLift (A : ℝ) (x : Space a) : Space ((a + 3) + 2) :=
  terminalGraphLift (additiveAEndpointRatioExpressions C A)
    (terminalBranchLift (additiveAActionLogBranch C A) x)

theorem additiveAEndpointRatioGraph_actual_base (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    terminalBranchLift (additiveAActionLogBranch C A) x ∈ (additiveAEndpointRatioGraph C A).base := by
  refine ⟨((additiveAActionLogGraph C A hA).tied x hx).1, ?_⟩
  intro j
  fin_cases j <;> exact additiveAEndpointRatioExpression_positive C A hA _ hx

theorem additiveAEndpointRatioGraph_actual_tied (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    additiveAEndpointGraphLift C A x ∈ (additiveAEndpointRatioGraph C A).ambient ∧
      (additiveAEndpointRatioGraph C A).equation (additiveAEndpointGraphLift C A x) = 0 :=
  (additiveAEndpointRatioGraph C A).tied _ (additiveAEndpointRatioGraph_actual_base C A hA hx)

theorem additiveAEndpointRatioGraph_positive (A : ℝ) {z : Space ((a + 3) + 2)}
    (hz : z ∈ (additiveAEndpointRatioGraph C A).ambient) (right : Bool) :
    0 < z ((if right then (1 : Fin 2) else 0).natAdd (a + 3)) :=
  hz.2 _

end Hilbert16.RawPackets
