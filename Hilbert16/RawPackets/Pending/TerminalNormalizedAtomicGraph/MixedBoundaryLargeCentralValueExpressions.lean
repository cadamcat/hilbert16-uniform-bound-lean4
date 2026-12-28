import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeStateRatioProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReciprocalGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearEndpointKernelExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Absolute central source values supply the final normalized endpoint -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def centralRatioEmbedding (O : MixedBoundaryLargeSecondaryOperationData B) :
    Fin (a+2) ↪ Fin (a+MixedBoundaryLargeCentralExtra a D.spec) :=
  O.stateRatioEmbedding.trans
    (terminalExtensionOldEmbedding a (MixedBoundaryFirstSourceExtra a D.spec+1)
      (MixedBoundaryLargeAnchorArity a D.spec))

theorem centralSourceGraph_old (x : Space a) :
    terminalExtensionOldProjection a (MixedBoundaryFirstSourceExtra a D.spec+1)
      (MixedBoundaryLargeAnchorArity a D.spec)
      (Fin.append x (O.centralSourceGraph.branch x)) = Fin.append x (O.firstEndpointStateGraph.branch x) := by
  have hb : O.centralSourceGraph.branch x = Fin.append (O.firstEndpointStateGraph.branch x)
      (fun j => (O.centralArgumentExpressions j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedBoundaryLargeCentralExtra a D.spec) =>
    terminalExtensionOldProjection a (MixedBoundaryFirstSourceExtra a D.spec+1)
      (MixedBoundaryLargeAnchorArity a D.spec) (Fin.append x v)) hb).trans
        (terminalExtensionOldProjection_append x _ _)

theorem centralSourceGraph_ratio (x : Space a) :
    (fun j => (Fin.append x (O.centralSourceGraph.branch x)) (O.centralRatioEmbedding j)) =
      Fin.append x (D.reciprocalGraph.branch x) := by
  let z := Fin.append x (O.centralSourceGraph.branch x)
  have hp := (terminalExtensionOldEmbedding_projection z).trans (O.centralSourceGraph_old x)
  exact (congrArg (fun v : Space (a+(MixedBoundaryFirstSourceExtra a D.spec+1)) =>
    fun j => v (O.stateRatioEmbedding j)) hp).trans (O.firstEndpointStateGraph_ratio x)

def centralReciprocalLinear : Space (a+MixedBoundaryLargeCentralExtra a D.spec) →L[ℝ]
    Space (MixedOriginalArity D.spec+2) :=
  D.reciprocalLinear.comp (ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (O.centralRatioEmbedding j))

theorem centralReciprocalLinear_branch (x : Space a) :
    O.centralReciprocalLinear (Fin.append x (O.centralSourceGraph.branch x)) =
      terminalGraphLift (mixedReciprocalRatios D.referenceCertificate) (D.referencePoint x) := by
  change D.reciprocalLinear (fun j => (Fin.append x (O.centralSourceGraph.branch x))
    (O.centralRatioEmbedding j)) = _
  rw [O.centralSourceGraph_ratio x]
  exact D.reciprocalLinear_branch x

def centralValueExpression : TerminalExpression O.centralSourceCalls :=
  terminalAppendedSourceValue O.firstEndpointStateCalls F.middleCall

theorem centralValueExpression_regular {z : Space (a+MixedBoundaryLargeCentralExtra a D.spec)}
    (hz : z ∈ O.centralSourceGraph.ambient) : O.centralValueExpression.RegularAt z :=
  (terminalAppendedSourceValue_regular O.firstEndpointStateCalls F.middleCall z).mpr hz.2

/-- The central source output is the absolute incoming state of the last
endpoint, on the full original independent domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem centralValueExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.centralValueExpression.eval (Fin.append x (O.centralSourceGraph.branch x)) = O.fullMiddleValue x := by
  exact (terminalAppendedSourceValue_eval O.firstEndpointStateCalls F.middleCall _).trans
    (congrArg F.source.room.kernel.transfer ((congrArg F.middleCall.arguments
      (O.centralSourceGraph_anchor hx)).trans (O.centralComposedAnchor_arguments x)))

def lastEndpointExpressions : Fin (MixedOriginalArity D.spec) → TerminalExpression O.centralSourceCalls :=
  mixedLinearEndpointKernelExpressions D.referenceCertificate O.centralSourceCalls F.cut false
    O.centralReciprocalLinear O.centralValueExpression

theorem lastEndpointExpressions_regular {z : Space (a+MixedBoundaryLargeCentralExtra a D.spec)}
    (hz : z ∈ O.centralSourceGraph.ambient) : ∀ j, (O.lastEndpointExpressions j).RegularAt z :=
  mixedLinearEndpointKernelExpressions_regular D.referenceCertificate O.centralSourceCalls F.cut false
    O.centralReciprocalLinear O.centralValueExpression z (O.centralValueExpression_regular hz)

theorem lastEndpointExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.lastEndpointExpressions j).eval (Fin.append x (O.centralSourceGraph.branch x))) =
      O.fullRightArguments x := by
  have hpos := D.arguments_positive hx.1.1.1.1
  have hL : (D.referenceCertificate.layout (D.referencePoint x)).1 ≠ 0 := by
    rw [D.reference_layout]; exact hpos.1.ne'
  have hW : (D.referenceCertificate.layout (D.referencePoint x)).2.1 ≠ 0 := by
    rw [D.reference_layout]; exact hpos.2.ne'
  have he := mixedLinearEndpointKernelExpressions_eval D.referenceCertificate O.centralSourceCalls F.cut false
    O.centralReciprocalLinear O.centralValueExpression (Fin.append x (O.centralSourceGraph.branch x))
    (D.referencePoint x) (O.centralReciprocalLinear_branch x) hL hW
  rw [D.reference_layout,O.centralValueExpression_eval hx] at he
  exact he

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
