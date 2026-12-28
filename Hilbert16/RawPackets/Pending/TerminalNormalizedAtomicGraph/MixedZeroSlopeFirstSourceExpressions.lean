import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstEndpointCopyGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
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
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def firstSourceArgumentExpressions :
    Fin (MixedIntegerArity S) → CallFreeTerminalExpression (a+(2+a)) :=
  mixedSeriesSourceExpressions C D.normalization Fin.elim0 (terminalExtensionNewEmbedding a 2 a)
    V.center T.cutData.cut (O.operation (true,true)).operation

theorem firstEndpoint_length {x : Space a} (hx : x ∈ O.fullDomain) :
    (C.layout (mixedUndampedLeftArguments C U.cut x)).1 ≠ 0 :=
  (mixedIntegerSeriesCutDomain_length C D.normalization T.cutData.cut
    (O.firstEndpoint_admitted hx).1.1.1).ne'

theorem firstSourceArgumentExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append x ((mixedFirstEndpointCopyGraph C U.cut).branch x))) =
      mixedIntegerSeriesArguments C (D.fieldRoom true) D.normalization T.cutData.cut
        (O.operation (true,true)).operation (mixedUndampedLeftArguments C U.cut x) := by
  have hp := mixedFirstEndpointCopyGraph_point C U.cut hx.1.1.1.1
  have hL : (C.layout (fun j => (Fin.append x ((mixedFirstEndpointCopyGraph C U.cut).branch x))
      (terminalExtensionNewEmbedding a 2 a j))).1 ≠ 0 := by
    rw [hp]
    exact O.firstEndpoint_length hx
  exact (mixedSeriesSourceExpressions_eval C D.normalization Fin.elim0
    (terminalExtensionNewEmbedding a 2 a) (D.fieldRoom true) T.cutData.cut
    (O.operation (true,true)).operation _ hL).trans
      (congrArg (mixedIntegerSeriesArguments C (D.fieldRoom true) D.normalization T.cutData.cut
        (O.operation (true,true)).operation) hp)

/-- The ordinary analytic guard and every independent source argument
are regular on the actual branch over the open finite-source domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem firstSourceArgumentExpressions_regular {x : Space a} (hx : x ∈ O.firstFiniteSourceDomain) :
    ∀ j, (O.firstSourceArgumentExpressions j).RegularAt
      (Fin.append x ((mixedFirstEndpointCopyGraph C U.cut).branch x)) := by
  let y := mixedUndampedLeftArguments C U.cut x
  let z := Fin.append x ((mixedFirstEndpointCopyGraph C U.cut).branch x)
  let ι := terminalExtensionNewEmbedding a 2 a
  have hp : (fun j => z (ι j)) = y := mixedFirstEndpointCopyGraph_point C U.cut hx.1.1.1.1.1
  have hL : (C.layout (fun j => z (ι j))).1 ≠ 0 := by rw [hp]; exact O.firstEndpoint_length hx.1
  have hq : D.normalization.clock (C.layout (fun j => z (ι j))).1 ≠ 0 := by
    rw [hp]
    exact (O.firstEndpoint_admitted hx.1).1.1.1.1.ne'
  have hs : |(T.cutData.cut/D.normalization.clock (C.layout (fun j => z (ι j))).1)*
      (C.layout (fun j => z (ι j))).2.1| < 1 := by rw [hp]; exact hx.2
  have hb : mixedIntegerSeriesLeft C D.normalization T.cutData.cut (fun j => z (ι j)) ∈
      Metric.ball (O.operation (true,true)).operation.center (O.operation (true,true)).operation.radius := by
    rw [hp]
    exact (O.firstEndpoint_admitted hx.1).1.1.2
  exact mixedSeriesStateExpressions_regular C D.normalization Fin.elim0 ι V.center T.cutData.cut _ z hq
    (mixedSeriesFirstValueExpression_regular C D.normalization Fin.elim0 ι T.cutData.cut
      (O.operation (true,true)).operation z hL hq hs hb)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
