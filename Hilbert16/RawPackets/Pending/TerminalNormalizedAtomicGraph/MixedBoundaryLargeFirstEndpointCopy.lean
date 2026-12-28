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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReciprocalGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstEndpointCopyGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalLinearCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The first normalized endpoint as an independent copy of all old arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

def firstEndpointCopyExpressions (j : Fin (MixedOriginalArity D.spec)) :
    CallFreeTerminalExpression (a+2) :=
  linearPullbackTerminal D.reciprocalLinear
    (mixedReciprocalFirstEndpointExpressions D.referenceCertificate F.cut j)
    (mixedReciprocalFirstEndpointExpressions_linearCompatible D.referenceCertificate F.cut j)

theorem firstEndpointCopyExpressions_regular (z : Space (a+2)) :
    ∀ j, (F.firstEndpointCopyExpressions j).RegularAt z := by
  intro j
  apply (linearPullbackTerminal_regular _ _ _ _).mpr
  exact mixedReciprocalFirstEndpointExpressions_regular D.referenceCertificate F.cut _ j

/-- The first endpoint input is the old independent input coordinate.
No original solution value or numerical reference admission is used in
its finite formula. Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem firstEndpointCopyExpressions_eval {x : Space a} (hx : x ∈ K.domain) :
    (fun j => (F.firstEndpointCopyExpressions j).eval
      (Fin.append x (D.reciprocalGraph.branch x))) = F.leftArguments x := by
  have hp := D.arguments_positive hx
  have hL : (D.referenceCertificate.layout (D.referencePoint x)).1 ≠ 0 := by
    rw [D.reference_layout]; exact hp.1.ne'
  have hW : (D.referenceCertificate.layout (D.referencePoint x)).2.1 ≠ 0 := by
    rw [D.reference_layout]; exact hp.2.ne'
  simp only [firstEndpointCopyExpressions,linearPullbackTerminal_eval,D.reciprocalLinear_branch]
  have he := mixedReciprocalEndpointExpressions_eval D.referenceCertificate F.cut true
    (mixedReciprocalOldExpression (mixedInputExpression D.referenceCertificate)) (D.referencePoint x) hL hW
  change (fun j => (mixedReciprocalFirstEndpointExpressions D.referenceCertificate F.cut j).eval _) = _
  rw [show (fun j => (mixedReciprocalFirstEndpointExpressions D.referenceCertificate F.cut j).eval
      (terminalGraphLift (mixedReciprocalRatios D.referenceCertificate) (D.referencePoint x))) = _ from he]
  rw [mixedReciprocalOldExpression_eval,mixedInputExpression_eval,D.reference_layout]
  rfl

def firstEndpointCopyGraph : RegularGraph a (2+MixedOriginalArity D.spec) :=
  terminalRegularGraphExtension D.reciprocalGraph F.firstEndpointCopyExpressions
    (fun z _ => F.firstEndpointCopyExpressions_regular z)

def firstEndpointCopyEquations :=
  terminalExtensionEquationExpressions D.reciprocalEquations F.firstEndpointCopyExpressions

theorem firstEndpointCopyEquations_finite {z : Space (a+(2+MixedOriginalArity D.spec))}
    (hz : z ∈ F.firstEndpointCopyGraph.ambient) :
    ∀ j, (F.firstEndpointCopyEquations j).RegularAt z ∧
      (F.firstEndpointCopyEquations j).eval z = F.firstEndpointCopyGraph.equation z j :=
  terminalExtensionEquationExpressions_finite D.reciprocalGraph D.reciprocalEquations
    (fun _ hy => D.reciprocalEquations_finite hy) F.firstEndpointCopyExpressions
    (fun z _ => F.firstEndpointCopyExpressions_regular z) z hz

theorem firstEndpointCopyGraph_point {x : Space a} (hx : x ∈ K.domain) :
    (fun j => (Fin.append x (F.firstEndpointCopyGraph.branch x))
      (terminalExtensionNewEmbedding a 2 (MixedOriginalArity D.spec) j)) = F.leftArguments x := by
  rw [terminalExtensionNewEmbedding_projection]
  change terminalExtensionNewProjection a 2 (MixedOriginalArity D.spec)
    (Fin.append x (Fin.append (D.reciprocalGraph.branch x) _)) = _
  rw [terminalExtensionNewProjection_append]
  exact F.firstEndpointCopyExpressions_eval hx

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
