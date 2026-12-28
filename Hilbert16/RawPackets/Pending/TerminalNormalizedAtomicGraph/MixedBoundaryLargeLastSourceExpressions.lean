import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceCallRegularity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # The final actual source arguments on independent endpoint coordinates -/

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

def lastSourceArgumentExpressions :
    Fin (MixedIntegerArity D.spec) → TerminalExpression O.lastEndpointCalls :=
  mixedSeriesSourceExpressions D.referenceCertificate T.normalization O.lastEndpointCalls
    (terminalExtensionNewEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec))
    F.interior.center B.cutData.cut (O.operation (false,true)).operation

theorem lastSourceArgumentExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append x (O.lastEndpointGraph.branch x))) =
      mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom false) T.normalization B.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  let z := Fin.append x (O.lastEndpointGraph.branch x)
  let ι := terminalExtensionNewEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec)
  have hp : (fun j => z (ι j)) = O.fullRightArguments x :=
    (terminalExtensionNewEmbedding_projection z).trans (O.lastEndpointGraph_arguments hx)
  have hL : (D.referenceCertificate.layout (fun j => z (ι j))).1 ≠ 0 := by
    rw [hp]
    exact O.lastEndpoint_length hx
  exact (mixedSeriesSourceExpressions_eval D.referenceCertificate T.normalization O.lastEndpointCalls ι
    (T.fieldRoom false) B.cutData.cut (O.operation (false,true)).operation z hL).trans
      (congrArg (mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom false) T.normalization B.cutData.cut
        (O.operation (false,true)).operation) hp)

/-- The final endpoint source has regular finite arguments on its actual
branch. Its ordinary guard uses the vanishing cut correction, keeping all
independent coefficient copies and the same ordinary operation.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem lastSourceArgumentExpressions_regular {x : Space a} (hx : x ∈ O.lastFiniteSourceDomain) :
    ∀ j, (O.lastSourceArgumentExpressions j).RegularAt
      (Fin.append x (O.lastEndpointGraph.branch x)) := by
  exact mixedSeriesSourceExpressions_calls_regular_of_domain D.referenceCertificate (T.fieldRoom false)
    T.normalization (T.source false) O.lastEndpointCalls
    (terminalExtensionNewEmbedding a (MixedBoundaryLargeCentralExtra a D.spec) (MixedOriginalArity D.spec))
    B.cutData.cut (O.seriesOperations false) (Fin.append x (O.lastEndpointGraph.branch x))
    (O.fullRightArguments x)
    ((terminalExtensionNewEmbedding_projection _).trans (O.lastEndpointGraph_arguments hx.1.1))
    (O.lastEndpoint_admitted hx.1.1) hx.2

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
