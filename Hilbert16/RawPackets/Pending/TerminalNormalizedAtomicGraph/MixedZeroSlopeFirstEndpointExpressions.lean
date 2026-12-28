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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstEndpointCopyGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The first endpoint transfer as a finite same-source expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedFirstSourceExtra (a : ℕ) (S : MixedSpec) := (2+a)+MixedIntegerArity S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def firstSourceEndpointEmbedding (_O : MixedZeroSlopeSecondaryOperationData T) :
    Fin a ↪ Fin (a+MixedFirstSourceExtra a S) :=
  (terminalExtensionNewEmbedding a 2 a).trans
    (terminalExtensionOldEmbedding a (2+a) (MixedIntegerArity S))

theorem firstSourceGraph_endpoint {x : Space a} (hx : x ∈ K.domain) :
    (fun j => (Fin.append x (O.firstSourceGraph.branch x)) (O.firstSourceEndpointEmbedding j)) =
      mixedUndampedLeftArguments C U.cut x := by
  let z := Fin.append x (O.firstSourceGraph.branch x)
  have hp : terminalExtensionOldProjection a (2+a) (MixedIntegerArity S) z =
      Fin.append x ((mixedFirstEndpointCopyGraph C U.cut).branch x) := by
    have hb : O.firstSourceGraph.branch x = Fin.append (O.firstSourceEntryGraph.branch x)
        (fun j => (O.firstSourceArgumentExpressions j).eval (Fin.append x (O.firstSourceEntryGraph.branch x))) := rfl
    exact (congrArg (fun v : Space (MixedFirstSourceExtra a S) =>
      terminalExtensionOldProjection a (2+a) (MixedIntegerArity S) (Fin.append x v)) hb).trans
        (by rw [terminalExtensionOldProjection_append]; rfl)
  exact (congrArg (fun w : Space (a+(2+a)) => fun j => w (terminalExtensionNewEmbedding a 2 a j))
    ((terminalExtensionOldEmbedding_projection z).trans hp)).trans
      (mixedFirstEndpointCopyGraph_point C U.cut hx)

def firstSourceMiddleExpression (O : MixedZeroSlopeSecondaryOperationData T) :
    TerminalExpression O.firstSourceCalls :=
  .add (terminalAppendedSourceValue (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+a))) (D.source true).call)
    (.constant V.center)

theorem firstSourceMiddleExpression_regular {z : Space (a+MixedFirstSourceExtra a S)}
    (hz : z ∈ O.firstSourceGraph.ambient) : O.firstSourceMiddleExpression.RegularAt z :=
  ⟨(terminalAppendedSourceValue_regular _ (D.source true).call z).mpr hz.2,trivial⟩

theorem firstSourceMiddleExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.firstSourceMiddleExpression.eval (Fin.append x (O.firstSourceGraph.branch x)) =
      mixedIntegerSeriesMiddle C (D.fieldRoom true) D.normalization (D.source true) T.cutData.cut
        (O.operation (true,true)).operation (mixedUndampedLeftArguments C U.cut x) := by
  change (terminalAppendedSourceValue _ _).eval _ + V.center = _
  exact (congrArg (fun u => u+V.center)
    (terminalAppendedSourceValue_eval (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+a))) (D.source true).call _)).trans
      (congrArg (fun y => (D.source true).room.kernel.transfer y+V.center) (O.firstSourceGraph_arguments hx))

def firstEndpointLastExpressions : Fin a → TerminalExpression O.firstSourceCalls :=
  mixedSeriesStripExpressions C D.normalization O.firstSourceCalls O.firstSourceEndpointEmbedding
    T.cutData.cut false O.firstSourceMiddleExpression

def firstEndpointValueExpression : TerminalExpression O.firstSourceCalls :=
  .analytic a (O.operation (true,false)).operation O.firstEndpointLastExpressions

/-- The last ordinary operation reads the same actual source output.
Its tuple remains an independent finite expression in copied endpoint
coordinates; no original solution occurs in this formula.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem firstEndpointLastExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.firstEndpointLastExpressions j).eval (Fin.append x (O.firstSourceGraph.branch x))) =
      mixedIntegerSeriesRight C (D.fieldRoom true) D.normalization (D.source true) T.cutData.cut
        (O.operation (true,true)).operation (mixedUndampedLeftArguments C U.cut x) := by
  have hp := O.firstSourceGraph_endpoint hx.1.1.1.1
  have hL : (C.layout (fun j => (Fin.append x (O.firstSourceGraph.branch x))
      (O.firstSourceEndpointEmbedding j))).1 ≠ 0 := by rw [hp]; exact O.firstEndpoint_length hx
  exact (mixedSeriesStripExpressions_eval C D.normalization O.firstSourceCalls O.firstSourceEndpointEmbedding
    T.cutData.cut false O.firstSourceMiddleExpression _ hL).trans
      (congrArg₂ (fun y u => mixedEndpointArguments C
        (T.cutData.cut/D.normalization.clock (C.layout y).1) false y u) hp (O.firstSourceMiddleExpression_eval hx))

theorem firstEndpointValueExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.firstEndpointValueExpression.eval (Fin.append x (O.firstSourceGraph.branch x)) = O.fullFirstValue x :=
  congrArg (O.operation (true,false)).operation.value (O.firstEndpointLastExpressions_eval hx)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
