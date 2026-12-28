import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointKernelExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeStateRatioProjection
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The central source value and original reciprocal coordinates -/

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

def centralRatioEmbedding (O : MixedZeroSlopeSecondaryOperationData T) :
    Fin (a+2) ↪ Fin (a+MixedZeroCentralExtra a S) :=
  O.stateRatioEmbedding.trans
    (terminalExtensionOldEmbedding a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S))

theorem centralSourceGraph_old (x : Space a) :
    terminalExtensionOldProjection a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S)
      (Fin.append x (O.centralSourceGraph.branch x)) = Fin.append x (O.firstEndpointStateGraph.branch x) := by
  have hb : O.centralSourceGraph.branch x = Fin.append (O.firstEndpointStateGraph.branch x)
      (fun j => (O.centralArgumentExpressions j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedZeroCentralExtra a S) =>
    terminalExtensionOldProjection a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S)
      (Fin.append x v)) hb).trans (terminalExtensionOldProjection_append x _ _)

/-- The reciprocal coordinates remain independent old coordinates even
when the central transfer is read as a primitive value.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem centralSourceGraph_ratio (x : Space a) :
    (fun j => (Fin.append x (O.centralSourceGraph.branch x)) (O.centralRatioEmbedding j)) =
      terminalGraphLift (mixedReciprocalRatios C) x := by
  let z := Fin.append x (O.centralSourceGraph.branch x)
  have hp := (terminalExtensionOldEmbedding_projection z).trans (O.centralSourceGraph_old x)
  exact (congrArg (fun v : Space (a+(MixedFirstSourceExtra a S+1)) =>
    fun j => v (O.stateRatioEmbedding j)) hp).trans (O.firstEndpointStateGraph_ratio x)

def centralValueExpression : TerminalExpression O.centralSourceCalls :=
  terminalAppendedSourceValue O.firstEndpointStateCalls U.middleCall

theorem centralValueExpression_regular {z : Space (a+MixedZeroCentralExtra a S)}
    (hz : z ∈ O.centralSourceGraph.ambient) : O.centralValueExpression.RegularAt z :=
  (terminalAppendedSourceValue_regular O.firstEndpointStateCalls U.middleCall z).mpr hz.2

theorem centralValueExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.centralValueExpression.eval (Fin.append x (O.centralSourceGraph.branch x)) = O.fullMiddleValue x := by
  exact (terminalAppendedSourceValue_eval O.firstEndpointStateCalls U.middleCall _).trans
    (congrArg U.source.room.kernel.transfer ((congrArg U.middleCall.arguments
      (O.centralSourceGraph_anchor hx)).trans (O.centralComposedAnchor_arguments x)))

def lastEndpointExpressions : Fin a → TerminalExpression O.centralSourceCalls :=
  mixedEndpointKernelExpressions C O.centralSourceCalls U.cut false O.centralRatioEmbedding O.centralValueExpression

theorem lastEndpointExpressions_regular {z : Space (a+MixedZeroCentralExtra a S)}
    (hz : z ∈ O.centralSourceGraph.ambient) : ∀ j, (O.lastEndpointExpressions j).RegularAt z :=
  mixedEndpointKernelExpressions_regular C O.centralSourceCalls U.cut false O.centralRatioEmbedding
    O.centralValueExpression z (O.centralValueExpression_regular hz)

theorem lastEndpointExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.lastEndpointExpressions j).eval (Fin.append x (O.centralSourceGraph.branch x))) =
      O.fullRightArguments x := by
  have had := (C.admitted x).mp hx.1.1.1.1
  exact (mixedEndpointKernelExpressions_eval C O.centralSourceCalls U.cut false O.centralRatioEmbedding
    O.centralValueExpression _ x (O.centralSourceGraph_ratio x) had.1.ne' had.2.1.ne').trans
      (congrArg (mixedEndpointArguments C (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) false x)
        (O.centralValueExpression_eval hx))

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
