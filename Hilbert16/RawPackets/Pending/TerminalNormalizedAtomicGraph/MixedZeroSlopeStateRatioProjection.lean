import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEmbeddedMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstEndpointCopyGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
/-! # The original reciprocal coordinates survive the first endpoint state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def stateRatioEmbedding (_O : MixedZeroSlopeSecondaryOperationData T) :
    Fin (a+2) ↪ Fin (a+(MixedFirstSourceExtra a S+1)) :=
  ((terminalExtensionOldEmbedding a 2 a).trans
    (terminalExtensionOldEmbedding a (2+a) (MixedIntegerArity S))).trans
      (terminalExtensionOldEmbedding a (MixedFirstSourceExtra a S) 1)

/-- All original old and reciprocal coordinates are retained literally
under the endpoint, source and value-state extensions.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem firstEndpointStateGraph_ratio (x : Space a) :
    (fun j => (Fin.append x (O.firstEndpointStateGraph.branch x)) (O.stateRatioEmbedding j)) =
      terminalGraphLift (mixedReciprocalRatios C) x := by
  let y := Fin.append x ((mixedFirstEndpointCopyGraph C U.cut).branch x)
  let z := Fin.append x (O.firstSourceGraph.branch x)
  let w := Fin.append x (O.firstEndpointStateGraph.branch x)
  have h1 : (fun j => w (terminalExtensionOldEmbedding a (MixedFirstSourceExtra a S) 1 j)) = z :=
    (terminalExtensionOldEmbedding_projection w).trans (O.firstEndpointStateGraph_old x)
  have h2 : (fun j => z (terminalExtensionOldEmbedding a (2+a) (MixedIntegerArity S) j)) = y := by
    have hb : O.firstSourceGraph.branch x = Fin.append (O.firstSourceEntryGraph.branch x)
        (fun j => (O.firstSourceArgumentExpressions j).eval (Fin.append x (O.firstSourceEntryGraph.branch x))) := rfl
    have hp := (congrArg (fun v : Space (MixedFirstSourceExtra a S) =>
      terminalExtensionOldProjection a (2+a) (MixedIntegerArity S) (Fin.append x v)) hb).trans
        (terminalExtensionOldProjection_append x _ _)
    exact (terminalExtensionOldEmbedding_projection z).trans hp
  have h3 : (fun j => y (terminalExtensionOldEmbedding a 2 a j)) =
      terminalGraphLift (mixedReciprocalRatios C) x := by
    have hb : (mixedFirstEndpointCopyGraph C U.cut).branch x = Fin.append
        ((mixedReciprocalRatioGraph C).branch x)
        (fun j => (mixedReciprocalFirstEndpointExpressions C U.cut j).eval
          (terminalGraphLift (mixedReciprocalRatios C) x)) := rfl
    have hp := (congrArg (fun v : Space (2+a) =>
      terminalExtensionOldProjection a 2 a (Fin.append x v)) hb).trans
        (terminalExtensionOldProjection_append x _ _)
    exact (terminalExtensionOldEmbedding_projection y).trans hp
  exact (congrArg (fun v : Space (a+MixedFirstSourceExtra a S) => fun j =>
    v (terminalExtensionOldEmbedding a (2+a) (MixedIntegerArity S) (terminalExtensionOldEmbedding a 2 a j))) h1).trans
      ((congrArg (fun v : Space (a+(2+a)) => fun j => v (terminalExtensionOldEmbedding a 2 a j)) h2).trans h3)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
