import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesFinalRegularity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # A full independent analytic room for the first endpoint value -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

theorem firstEndpointValueExpression_regular {x : Space a} (hx : x ∈ O.firstFiniteSourceDomain) :
    O.firstEndpointValueExpression.RegularAt (Fin.append x (O.firstSourceGraph.branch x)) := by
  exact mixedSeriesFinalExpression_regular_of_domain D.referenceCertificate (T.fieldRoom true)
    T.normalization (T.source true) O.firstSourceCalls O.firstSourceEndpointEmbedding B.cutData.cut
    (O.seriesOperations true) O.firstSourceMiddleExpression (Fin.append x (O.firstSourceGraph.branch x))
    (F.leftArguments x) (O.firstSourceGraph_endpoint hx.1.1.1.1.1) (O.firstEndpoint_admitted hx.1) hx.2
    (O.firstSourceMiddleExpression_regular (O.firstSourceGraph.tied x hx).1)
    (O.firstEndpointLastExpressions_eval hx.1)

/-- Restrict the independent ambient by the last ordinary regular locus,
retaining the old base, equations, source block and its independent room.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def firstEndpointValueGraph : RegularGraph a (MixedBoundaryFirstSourceExtra a D.spec) :=
  terminalRegularGraphWithin O.firstSourceGraph {z | O.firstEndpointValueExpression.RegularAt z}
    (terminalExpression_regular_open _) (fun _ hx => O.firstEndpointValueExpression_regular hx)

theorem firstEndpointValueGraph_equations {z : Space (a+MixedBoundaryFirstSourceExtra a D.spec)}
    (hz : z ∈ O.firstEndpointValueGraph.ambient) :
    ∀ j, (O.firstSourceEquations j).RegularAt z ∧
      (O.firstSourceEquations j).eval z = O.firstEndpointValueGraph.equation z j :=
  O.firstSourceEquations_finite hz.1

theorem firstEndpointValueGraph_calls {z : Space (a+MixedBoundaryFirstSourceExtra a D.spec)}
    (hz : z ∈ O.firstEndpointValueGraph.ambient) :
    ∀ j, (O.firstSourceCalls j).arguments z ∈ (O.firstSourceCalls j).primitive.kernel.domain :=
  O.firstSourceCalls_admitted hz.1

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
