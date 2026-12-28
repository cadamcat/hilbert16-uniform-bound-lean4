import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFinalValueExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesFinalRegularity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The full finite three-source graph compiles every original independent jet -/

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

theorem finalValueExpression_regular {x : Space a} (hx : x ∈ O.lastFiniteSourceDomain) :
    O.finalValueExpression.RegularAt (Fin.append x (O.lastSourceGraph.branch x)) := by
  exact mixedSeriesFinalExpression_regular_of_domain D.referenceCertificate (T.fieldRoom false)
    T.normalization (T.source false) O.lastSourceCalls O.lastSourceEndpointEmbedding B.cutData.cut
    (O.seriesOperations false) O.lastSourceMiddleExpression (Fin.append x (O.lastSourceGraph.branch x))
    (O.fullRightArguments x) (O.lastSourceGraph_endpoint hx.1.1) (O.lastEndpoint_admitted hx.1.1) hx.2
    (O.lastSourceMiddleExpression_regular (O.lastSourceGraph.tied x hx).1)
    (O.lastEndpointLastExpressions_eval hx.1.1)

def finalValueGraph : RegularGraph a (MixedBoundaryLargeLastSourceExtra a D.spec) :=
  terminalRegularGraphWithin O.lastSourceGraph {z | O.finalValueExpression.RegularAt z}
    (terminalExpression_regular_open _) (fun _ hx => O.finalValueExpression_regular hx)

theorem finalValueGraph_equations {z : Space (a+MixedBoundaryLargeLastSourceExtra a D.spec)}
    (hz : z ∈ O.finalValueGraph.ambient) :
    ∀ j, (O.lastSourceEquations j).RegularAt z ∧
      (O.lastSourceEquations j).eval z = O.finalValueGraph.equation z j :=
  O.lastSourceEquations_finite hz.1

theorem finalValueGraph_calls {z : Space (a+MixedBoundaryLargeLastSourceExtra a D.spec)}
    (hz : z ∈ O.finalValueGraph.ambient) :
    ∀ j, (O.lastSourceCalls j).arguments z ∈ (O.lastSourceCalls j).primitive.kernel.domain :=
  O.lastSourceGraph_calls hz.1

/-- The exact open old-argument identity and finite three-source graph
construct every requested original independent jet. The state Jacobian
retains its nonzero determinant guard on the same actual branch.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def boundaryLargeImplicitRewriting (full : O.FullComposition) (words : Finset (List (Fin a))) :
    KernelJetRewriting K words :=
  terminalImplicitKernelRewriting (P := O.lastSourceCalls) words O.finalValueGraph
    (fun _ hx => hx.1.1.1.1.1.1)
    O.lastSourceEquations (fun _ hz => O.finalValueGraph_equations hz)
    (fun _ hz => O.finalValueGraph_calls hz) O.finalValueExpression (fun _ hz => hz.2)
    (fun _ hx => (O.finalValueExpression_eval hx.1.1).trans (full.2.2.2.1 _ hx.1.1).2.2.2.2)

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
