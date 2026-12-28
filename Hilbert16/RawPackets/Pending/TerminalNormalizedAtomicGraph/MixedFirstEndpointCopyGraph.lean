import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # An independent coordinate copy of the first endpoint tuple -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedFirstEndpointCopyGraph (A : ℝ) : RegularGraph a (2+a) :=
  terminalRegularGraphExtension (mixedReciprocalRatioGraph C)
    (mixedReciprocalFirstEndpointExpressions C A)
    (fun z _ j => mixedReciprocalFirstEndpointExpressions_regular C A z j)

def mixedFirstEndpointCopyEquations (A : ℝ) :
    Fin (2+a) → CallFreeTerminalExpression (a+(2+a)) :=
  terminalExtensionEquationExpressions (mixedReciprocalRatioEquations C)
    (mixedReciprocalFirstEndpointExpressions C A)

theorem mixedFirstEndpointCopyEquations_finite (A : ℝ) {z : Space (a+(2+a))}
    (hz : z ∈ (mixedFirstEndpointCopyGraph C A).ambient) :
    ∀ j, (mixedFirstEndpointCopyEquations C A j).RegularAt z ∧
      (mixedFirstEndpointCopyEquations C A j).eval z = (mixedFirstEndpointCopyGraph C A).equation z j :=
  terminalExtensionEquationExpressions_finite (mixedReciprocalRatioGraph C)
    (mixedReciprocalRatioEquations C) (fun _ hy => mixedReciprocalRatioEquations_finite C hy)
    (mixedReciprocalFirstEndpointExpressions C A)
    (fun y _ j => mixedReciprocalFirstEndpointExpressions_regular C A y j) z hz

/-- The endpoint copy retains the literal independent argument tuple.
Its initial state is the old input coordinate, not a solution formula.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedFirstEndpointCopyGraph_point (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    (fun j => (Fin.append x ((mixedFirstEndpointCopyGraph C A).branch x))
      (terminalExtensionNewEmbedding a 2 a j)) = mixedUndampedLeftArguments C A x := by
  rw [terminalExtensionNewEmbedding_projection]
  change terminalExtensionNewProjection a 2 a
    (Fin.append x (Fin.append ((mixedReciprocalRatioGraph C).branch x) _)) = _
  rw [terminalExtensionNewProjection_append]
  change (fun j => (mixedReciprocalFirstEndpointExpressions C A j).eval
    (terminalGraphLift (mixedReciprocalRatios C) x)) = _
  rw [mixedReciprocalFirstEndpointExpressions_eval C A hx]
  unfold mixedUndampedLeftArguments mixedDampedEndpointArguments
  rw [(mixedEndpointTime_endpoints _).1,K.solution_initial x hx,C.input_identity x hx]
  rfl

end Hilbert16.RawPackets
