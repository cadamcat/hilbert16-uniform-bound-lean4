import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFinalValueExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The full finite three-source graph compiles every original independent jet -/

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

theorem finalValueExpression_regular {x : Space a} (hx : x ∈ O.lastFiniteSourceDomain) :
    O.finalValueExpression.RegularAt (Fin.append x (O.lastSourceGraph.branch x)) := by
  let z := Fin.append x (O.lastSourceGraph.branch x)
  have hp := O.lastSourceGraph_endpoint hx.1.1
  have hq : D.normalization.clock (C.layout (fun j => z (O.lastSourceEndpointEmbedding j))).1 ≠ 0 := by
    rw [hp]
    exact (O.lastEndpoint_admitted hx.1.1).1.1.1.1.ne'
  have hs : |(T.cutData.cut/D.normalization.clock (C.layout (fun j => z (O.lastSourceEndpointEmbedding j))).1)*
      (C.layout (fun j => z (O.lastSourceEndpointEmbedding j))).2.1| < 1 := by rw [hp]; exact hx.2
  refine ⟨mixedSeriesStripExpressions_regular C D.normalization O.lastSourceCalls
    O.lastSourceEndpointEmbedding T.cutData.cut false O.lastSourceMiddleExpression z hq hs
      (O.lastSourceMiddleExpression_regular (O.lastSourceGraph.tied x hx).1),?_⟩
  exact Eq.mpr (congrArg (fun y => y ∈ Metric.ball (O.operation (false,false)).operation.center
    (O.operation (false,false)).operation.radius) (O.lastEndpointLastExpressions_eval hx.1.1))
      (O.lastEndpoint_admitted hx.1.1).2

def finalValueGraph : RegularGraph a (MixedZeroLastSourceExtra a S) :=
  terminalRegularGraphWithin O.lastSourceGraph {z | O.finalValueExpression.RegularAt z}
    (terminalExpression_regular_open _) (fun _ hx => O.finalValueExpression_regular hx)

theorem finalValueGraph_equations {z : Space (a+MixedZeroLastSourceExtra a S)}
    (hz : z ∈ O.finalValueGraph.ambient) :
    ∀ j, (O.lastSourceEquations j).RegularAt z ∧
      (O.lastSourceEquations j).eval z = O.finalValueGraph.equation z j :=
  O.lastSourceEquations_finite hz.1

theorem finalValueGraph_calls {z : Space (a+MixedZeroLastSourceExtra a S)}
    (hz : z ∈ O.finalValueGraph.ambient) :
    ∀ j, (O.lastSourceCalls j).arguments z ∈ (O.lastSourceCalls j).primitive.kernel.domain :=
  O.lastSourceGraph_calls hz.1

/-- The exact open old-argument identity and finite three-source graph
construct every requested original independent jet. The state Jacobian
retains its nonzero determinant guard on the same actual branch.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def zeroSlopeImplicitRewriting (full : O.FullComposition) (words : Finset (List (Fin a))) :
    KernelJetRewriting K words :=
  terminalImplicitKernelRewriting (P := O.lastSourceCalls) words O.finalValueGraph
    (fun _ hx => hx.1.1.1.1.1.1)
    O.lastSourceEquations (fun _ hz => O.finalValueGraph_equations hz)
    (fun _ hz => O.finalValueGraph_calls hz) O.finalValueExpression (fun _ hz => hz.2)
    (fun _ hx => (O.finalValueExpression_eval hx.1.1).trans (full.2.2.2.1 _ hx.1.1).2.2.2.2)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
