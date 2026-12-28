import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointCopy
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReciprocalGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
/-! # The original reciprocal coordinates survive the first endpoint state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def stateRatioEmbedding (_O : MixedBoundaryLargeSecondaryOperationData B) :
    Fin (a+2) ↪ Fin (a+(MixedBoundaryFirstSourceExtra a D.spec+1)) :=
  ((terminalExtensionOldEmbedding a 2 (MixedOriginalArity D.spec)).trans
    (terminalExtensionOldEmbedding a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec))).trans
      (terminalExtensionOldEmbedding a (MixedBoundaryFirstSourceExtra a D.spec) 1)

/-- All original old and reciprocal coordinates are retained literally
under the endpoint, source and value-state extensions.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem firstEndpointStateGraph_ratio (x : Space a) :
    (fun j => (Fin.append x (O.firstEndpointStateGraph.branch x)) (O.stateRatioEmbedding j)) =
      Fin.append x (D.reciprocalGraph.branch x) := by
  let y := Fin.append x ((F.firstEndpointCopyGraph).branch x)
  let z := Fin.append x (O.firstSourceGraph.branch x)
  let w := Fin.append x (O.firstEndpointStateGraph.branch x)
  have h1 : (fun j => w (terminalExtensionOldEmbedding a (MixedBoundaryFirstSourceExtra a D.spec) 1 j)) = z :=
    (terminalExtensionOldEmbedding_projection w).trans (O.firstEndpointStateGraph_old x)
  have h2 : (fun j => z (terminalExtensionOldEmbedding a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec) j)) = y := by
    have hb : O.firstSourceGraph.branch x = Fin.append (O.firstSourceEntryGraph.branch x)
        (fun j => (O.firstSourceArgumentExpressions j).eval (Fin.append x (O.firstSourceEntryGraph.branch x))) := rfl
    have hp := (congrArg (fun v : Space (MixedBoundaryFirstSourceExtra a D.spec) =>
      terminalExtensionOldProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec) (Fin.append x v)) hb).trans
        (terminalExtensionOldProjection_append x _ _)
    exact (terminalExtensionOldEmbedding_projection z).trans hp
  have h3 : (fun j => y (terminalExtensionOldEmbedding a 2 (MixedOriginalArity D.spec) j)) =
      Fin.append x (D.reciprocalGraph.branch x) := by
    have hb : F.firstEndpointCopyGraph.branch x = Fin.append
        (D.reciprocalGraph.branch x)
        (fun j => (F.firstEndpointCopyExpressions j).eval
          (Fin.append x (D.reciprocalGraph.branch x))) := rfl
    have hp := (congrArg (fun v : Space (2+MixedOriginalArity D.spec) =>
      terminalExtensionOldProjection a 2 (MixedOriginalArity D.spec) (Fin.append x v)) hb).trans
        (terminalExtensionOldProjection_append x _ _)
    exact (terminalExtensionOldEmbedding_projection y).trans hp
  exact (congrArg (fun v : Space (a+MixedBoundaryFirstSourceExtra a D.spec) => fun j =>
    v (terminalExtensionOldEmbedding a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec) (terminalExtensionOldEmbedding a 2 (MixedOriginalArity D.spec) j))) h1).trans
      ((congrArg (fun v : Space (a+(2+MixedOriginalArity D.spec)) => fun j => v (terminalExtensionOldEmbedding a 2 (MixedOriginalArity D.spec) j)) h2).trans h3)

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
