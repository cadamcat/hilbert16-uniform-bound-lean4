import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # The full seven-stage transfer as a finite same-source expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def lastSourceEndpointEmbedding (_O : MixedZeroSlopeSecondaryOperationData T) :
    Fin a ↪ Fin (a+MixedZeroLastSourceExtra a S) :=
  (terminalExtensionNewEmbedding a (MixedZeroCentralExtra a S) a).trans
    (terminalExtensionOldEmbedding a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S))

theorem lastSourceGraph_endpoint {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (Fin.append x (O.lastSourceGraph.branch x)) (O.lastSourceEndpointEmbedding j)) =
      O.fullRightArguments x := by
  let z := Fin.append x (O.lastSourceGraph.branch x)
  have hp := (terminalExtensionOldEmbedding_projection z).trans (O.lastSourceGraph_old x)
  exact (congrArg (fun w : Space (a+(MixedZeroCentralExtra a S+a)) =>
    fun j => w (terminalExtensionNewEmbedding a (MixedZeroCentralExtra a S) a j)) hp).trans
      ((terminalExtensionNewEmbedding_projection _).trans (O.lastEndpointGraph_arguments hx))

def lastSourceMiddleExpression : TerminalExpression O.lastSourceCalls :=
  .add (terminalAppendedSourceValue O.lastEndpointCalls (D.source false).call) (.constant V.center)

theorem lastSourceMiddleExpression_regular {z : Space (a+MixedZeroLastSourceExtra a S)}
    (hz : z ∈ O.lastSourceGraph.ambient) : O.lastSourceMiddleExpression.RegularAt z :=
  ⟨(terminalAppendedSourceValue_regular _ (D.source false).call z).mpr hz.2,trivial⟩

theorem lastSourceMiddleExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.lastSourceMiddleExpression.eval (Fin.append x (O.lastSourceGraph.branch x)) =
      mixedIntegerSeriesMiddle C (D.fieldRoom false) D.normalization (D.source false) T.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  change (terminalAppendedSourceValue _ _).eval _ + V.center = _
  exact (congrArg (fun u => u+V.center)
    (terminalAppendedSourceValue_eval O.lastEndpointCalls (D.source false).call _)).trans
      (congrArg (fun y => (D.source false).room.kernel.transfer y+V.center) (O.lastSourceGraph_arguments hx))

def lastEndpointLastExpressions : Fin a → TerminalExpression O.lastSourceCalls :=
  mixedSeriesStripExpressions C D.normalization O.lastSourceCalls O.lastSourceEndpointEmbedding
    T.cutData.cut false O.lastSourceMiddleExpression

def finalValueExpression : TerminalExpression O.lastSourceCalls :=
  .analytic a (O.operation (false,false)).operation O.lastEndpointLastExpressions

/-- The final ordinary operation reads the same third source transfer,
with all arguments retained as independent finite expressions.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem lastEndpointLastExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.lastEndpointLastExpressions j).eval (Fin.append x (O.lastSourceGraph.branch x))) =
      mixedIntegerSeriesRight C (D.fieldRoom false) D.normalization (D.source false) T.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  have hp := O.lastSourceGraph_endpoint hx
  have hL : (C.layout (fun j => (Fin.append x (O.lastSourceGraph.branch x))
      (O.lastSourceEndpointEmbedding j))).1 ≠ 0 := by rw [hp]; exact O.lastEndpoint_length hx
  exact (mixedSeriesStripExpressions_eval C D.normalization O.lastSourceCalls O.lastSourceEndpointEmbedding
    T.cutData.cut false O.lastSourceMiddleExpression _ hL).trans
      (congrArg₂ (fun y u => mixedEndpointArguments C
        (T.cutData.cut/D.normalization.clock (C.layout y).1) false y u) hp (O.lastSourceMiddleExpression_eval hx))

theorem finalValueExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.finalValueExpression.eval (Fin.append x (O.lastSourceGraph.branch x)) = O.fullTransfer x :=
  congrArg (O.operation (false,false)).operation.value (O.lastEndpointLastExpressions_eval hx)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
