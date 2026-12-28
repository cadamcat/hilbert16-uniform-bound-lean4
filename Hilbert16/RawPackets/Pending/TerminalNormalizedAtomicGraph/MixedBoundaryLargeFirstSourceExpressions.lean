import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointCopy
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceRegularity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The first actual source arguments on independent endpoint coordinates -/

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

def firstSourceArgumentExpressions :
    Fin (MixedIntegerArity D.spec) → CallFreeTerminalExpression (a+(2+MixedOriginalArity D.spec)) :=
  mixedSeriesSourceExpressions D.referenceCertificate T.normalization Fin.elim0 (terminalExtensionNewEmbedding a 2 (MixedOriginalArity D.spec))
    F.interior.center B.cutData.cut (O.operation (true,true)).operation

theorem firstEndpoint_length {x : Space a} (hx : x ∈ O.fullDomain) :
    (D.referenceCertificate.layout (F.leftArguments x)).1 ≠ 0 :=
  (mixedIntegerSeriesCutDomain_length D.referenceCertificate T.normalization B.cutData.cut
    (O.firstEndpoint_admitted hx).1.1.1).ne'

theorem firstSourceArgumentExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append x ((F.firstEndpointCopyGraph).branch x))) =
      mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom true) T.normalization B.cutData.cut
        (O.operation (true,true)).operation (F.leftArguments x) := by
  have hp := F.firstEndpointCopyGraph_point hx.1.1.1.1
  have hL : (D.referenceCertificate.layout (fun j => (Fin.append x ((F.firstEndpointCopyGraph).branch x))
      (terminalExtensionNewEmbedding a 2 (MixedOriginalArity D.spec) j))).1 ≠ 0 := by
    rw [hp]
    exact O.firstEndpoint_length hx
  exact (mixedSeriesSourceExpressions_eval D.referenceCertificate T.normalization Fin.elim0
    (terminalExtensionNewEmbedding a 2 (MixedOriginalArity D.spec)) (T.fieldRoom true) B.cutData.cut
    (O.operation (true,true)).operation _ hL).trans
      (congrArg (mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom true) T.normalization B.cutData.cut
        (O.operation (true,true)).operation) hp)

/-- The ordinary analytic guard and every independent source argument
are regular on the actual branch over the open finite-source domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem firstSourceArgumentExpressions_regular {x : Space a} (hx : x ∈ O.firstFiniteSourceDomain) :
    ∀ j, (O.firstSourceArgumentExpressions j).RegularAt
      (Fin.append x ((F.firstEndpointCopyGraph).branch x)) := by
  exact mixedSeriesSourceExpressions_regular_of_domain D.referenceCertificate (T.fieldRoom true)
    T.normalization (T.source true) (terminalExtensionNewEmbedding a 2 (MixedOriginalArity D.spec))
    B.cutData.cut (O.seriesOperations true) (Fin.append x (F.firstEndpointCopyGraph.branch x))
    (F.leftArguments x) (F.firstEndpointCopyGraph_point hx.1.1.1.1.1)
    (O.firstEndpoint_admitted hx.1) hx.2

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
