import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # A full independent analytic room for the first endpoint value -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

theorem firstEndpointValueExpression_regular {x : Space a} (hx : x ∈ O.firstFiniteSourceDomain) :
    O.firstEndpointValueExpression.RegularAt (Fin.append x (O.firstSourceGraph.branch x)) := by
  let z := Fin.append x (O.firstSourceGraph.branch x)
  have hp := O.firstSourceGraph_endpoint hx.1.1.1.1.1
  have hq : D.normalization.clock (C.layout (fun j => z (O.firstSourceEndpointEmbedding j))).1 ≠ 0 := by
    rw [hp]
    exact (O.firstEndpoint_admitted hx.1).1.1.1.1.ne'
  have hs : |(T.cutData.cut/D.normalization.clock (C.layout (fun j => z (O.firstSourceEndpointEmbedding j))).1)*
      (C.layout (fun j => z (O.firstSourceEndpointEmbedding j))).2.1| < 1 := by
    rw [hp]
    exact hx.2
  refine ⟨mixedSeriesStripExpressions_regular C D.normalization O.firstSourceCalls
    O.firstSourceEndpointEmbedding T.cutData.cut false O.firstSourceMiddleExpression z hq hs
      (O.firstSourceMiddleExpression_regular (O.firstSourceGraph.tied x hx).1),?_⟩
  exact Eq.mpr (congrArg (fun y => y ∈ ball (O.operation (true,false)).operation.center
    (O.operation (true,false)).operation.radius) (O.firstEndpointLastExpressions_eval hx.1))
      (O.firstEndpoint_admitted hx.1).2

/-- Restrict the independent ambient by the last ordinary regular locus,
retaining the old base, equations, source block and its independent room.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def firstEndpointValueGraph : RegularGraph a (MixedFirstSourceExtra a S) :=
  terminalRegularGraphWithin O.firstSourceGraph {z | O.firstEndpointValueExpression.RegularAt z}
    (terminalExpression_regular_open _) (fun _ hx => O.firstEndpointValueExpression_regular hx)

theorem firstEndpointValueGraph_equations {z : Space (a+MixedFirstSourceExtra a S)}
    (hz : z ∈ O.firstEndpointValueGraph.ambient) :
    ∀ j, (O.firstSourceEquations j).RegularAt z ∧
      (O.firstSourceEquations j).eval z = O.firstEndpointValueGraph.equation z j :=
  O.firstSourceEquations_finite hz.1

theorem firstEndpointValueGraph_calls {z : Space (a+MixedFirstSourceExtra a S)}
    (hz : z ∈ O.firstEndpointValueGraph.ambient) :
    ∀ j, (O.firstSourceCalls j).arguments z ∈ (O.firstSourceCalls j).primitive.kernel.domain :=
  O.firstSourceCalls_admitted hz.1

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
