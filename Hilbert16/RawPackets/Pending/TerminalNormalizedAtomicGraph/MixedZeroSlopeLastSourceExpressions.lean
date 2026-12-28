import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # The final actual source arguments on independent endpoint coordinates -/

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

def lastSourceArgumentExpressions :
    Fin (MixedIntegerArity S) → TerminalExpression O.lastEndpointCalls :=
  mixedSeriesSourceExpressions C D.normalization O.lastEndpointCalls
    (terminalExtensionNewEmbedding a (MixedZeroCentralExtra a S) a)
    V.center T.cutData.cut (O.operation (false,true)).operation

theorem lastSourceArgumentExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append x (O.lastEndpointGraph.branch x))) =
      mixedIntegerSeriesArguments C (D.fieldRoom false) D.normalization T.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  let z := Fin.append x (O.lastEndpointGraph.branch x)
  let ι := terminalExtensionNewEmbedding a (MixedZeroCentralExtra a S) a
  have hp : (fun j => z (ι j)) = O.fullRightArguments x :=
    (terminalExtensionNewEmbedding_projection z).trans (O.lastEndpointGraph_arguments hx)
  have hL : (C.layout (fun j => z (ι j))).1 ≠ 0 := by
    rw [hp]
    exact O.lastEndpoint_length hx
  exact (mixedSeriesSourceExpressions_eval C D.normalization O.lastEndpointCalls ι
    (D.fieldRoom false) T.cutData.cut (O.operation (false,true)).operation z hL).trans
      (congrArg (mixedIntegerSeriesArguments C (D.fieldRoom false) D.normalization T.cutData.cut
        (O.operation (false,true)).operation) hp)

/-- The final endpoint source has regular finite arguments on its actual
branch. Its ordinary guard uses the vanishing cut correction, keeping all
independent coefficient copies and the same ordinary operation.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem lastSourceArgumentExpressions_regular {x : Space a} (hx : x ∈ O.lastFiniteSourceDomain) :
    ∀ j, (O.lastSourceArgumentExpressions j).RegularAt
      (Fin.append x (O.lastEndpointGraph.branch x)) := by
  let z := Fin.append x (O.lastEndpointGraph.branch x)
  let ι := terminalExtensionNewEmbedding a (MixedZeroCentralExtra a S) a
  have hp : (fun j => z (ι j)) = O.fullRightArguments x :=
    (terminalExtensionNewEmbedding_projection z).trans (O.lastEndpointGraph_arguments hx.1.1)
  have hL : (C.layout (fun j => z (ι j))).1 ≠ 0 := by rw [hp]; exact O.lastEndpoint_length hx.1.1
  have hq : D.normalization.clock (C.layout (fun j => z (ι j))).1 ≠ 0 := by
    rw [hp]
    exact (O.lastEndpoint_admitted hx.1.1).1.1.1.1.ne'
  have hs : |(T.cutData.cut/D.normalization.clock (C.layout (fun j => z (ι j))).1)*
      (C.layout (fun j => z (ι j))).2.1| < 1 := by rw [hp]; exact hx.2
  have hb : mixedIntegerSeriesLeft C D.normalization T.cutData.cut (fun j => z (ι j)) ∈
      Metric.ball (O.operation (false,true)).operation.center (O.operation (false,true)).operation.radius := by
    rw [hp]
    exact (O.lastEndpoint_admitted hx.1.1).1.1.2
  exact mixedSeriesStateExpressions_regular C D.normalization O.lastEndpointCalls ι V.center T.cutData.cut _ z hq
    (mixedSeriesFirstValueExpression_regular C D.normalization O.lastEndpointCalls ι T.cutData.cut
      (O.operation (false,true)).operation z hL hq hs hb)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
