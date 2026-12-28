import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # The full seven-stage transfer as a finite same-source expression -/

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

def lastSourceEndpointEmbedding (_O : MixedBoundaryLargeSecondaryOperationData B) :
    Fin (MixedOriginalArity D.spec) ↪ Fin (a+MixedBoundaryLargeLastSourceExtra a D.spec) :=
  (terminalExtensionNewEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec)).trans
    (terminalExtensionOldEmbedding a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec))

theorem lastSourceGraph_endpoint {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (Fin.append x (O.lastSourceGraph.branch x)) (O.lastSourceEndpointEmbedding j)) =
      O.fullRightArguments x := by
  let z := Fin.append x (O.lastSourceGraph.branch x)
  have hp := (terminalExtensionOldEmbedding_projection z).trans (O.lastSourceGraph_old x)
  exact (congrArg (fun w : Space (a+(MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec)) =>
    fun j => w (terminalExtensionNewEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec) j)) hp).trans
      ((terminalExtensionNewEmbedding_projection _).trans (O.lastEndpointGraph_arguments hx))

def lastSourceMiddleExpression : TerminalExpression O.lastSourceCalls :=
  .add (terminalAppendedSourceValue O.lastEndpointCalls (T.source false).call) (.constant F.interior.center)

theorem lastSourceMiddleExpression_regular {z : Space (a+MixedBoundaryLargeLastSourceExtra a D.spec)}
    (hz : z ∈ O.lastSourceGraph.ambient) : O.lastSourceMiddleExpression.RegularAt z :=
  ⟨(terminalAppendedSourceValue_regular _ (T.source false).call z).mpr hz.2,trivial⟩

theorem lastSourceMiddleExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.lastSourceMiddleExpression.eval (Fin.append x (O.lastSourceGraph.branch x)) =
      mixedIntegerSeriesMiddle D.referenceCertificate (T.fieldRoom false) T.normalization (T.source false) B.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  change (terminalAppendedSourceValue _ _).eval _ + F.interior.center = _
  exact (congrArg (fun u => u+F.interior.center)
    (terminalAppendedSourceValue_eval O.lastEndpointCalls (T.source false).call _)).trans
      (congrArg (fun y => (T.source false).room.kernel.transfer y+F.interior.center) (O.lastSourceGraph_arguments hx))

def lastEndpointLastExpressions : Fin (MixedOriginalArity D.spec) → TerminalExpression O.lastSourceCalls :=
  mixedSeriesStripExpressions D.referenceCertificate T.normalization O.lastSourceCalls O.lastSourceEndpointEmbedding
    B.cutData.cut false O.lastSourceMiddleExpression

def finalValueExpression : TerminalExpression O.lastSourceCalls :=
  .analytic (MixedOriginalArity D.spec) (O.operation (false,false)).operation O.lastEndpointLastExpressions

/-- The final ordinary operation reads the same third source transfer,
with all arguments retained as independent finite expressions.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem lastEndpointLastExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.lastEndpointLastExpressions j).eval (Fin.append x (O.lastSourceGraph.branch x))) =
      mixedIntegerSeriesRight D.referenceCertificate (T.fieldRoom false) T.normalization (T.source false) B.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  have hp := O.lastSourceGraph_endpoint hx
  have hL : (D.referenceCertificate.layout (fun j => (Fin.append x (O.lastSourceGraph.branch x))
      (O.lastSourceEndpointEmbedding j))).1 ≠ 0 := by rw [hp]; exact O.lastEndpoint_length hx
  exact (mixedSeriesStripExpressions_eval D.referenceCertificate T.normalization O.lastSourceCalls O.lastSourceEndpointEmbedding
    B.cutData.cut false O.lastSourceMiddleExpression _ hL).trans
      (congrArg₂ (fun y u => mixedEndpointArguments D.referenceCertificate
        (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout y).1) false y u) hp (O.lastSourceMiddleExpression_eval hx))

theorem finalValueExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.finalValueExpression.eval (Fin.append x (O.lastSourceGraph.branch x)) = O.fullTransfer x :=
  congrArg (O.operation (false,false)).operation.value (O.lastEndpointLastExpressions_eval hx)

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
