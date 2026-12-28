import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Two actual source calls with independent admission on a finite central graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedZeroCentralExtra (a : ℕ) (S : MixedSpec) :=
  (MixedFirstSourceExtra a S+1)+MixedUndampedAnchorArity a S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

theorem centralArgumentExpressions_admitted {x : Space a} (hx : x ∈ O.firstEndpointStateGraph.base) :
    U.middleCall.arguments (fun j => (O.centralArgumentExpressions j).eval
      (Fin.append x (O.firstEndpointStateGraph.branch x))) ∈ U.middleCall.primitive.kernel.domain := by
  have ha := congrArg U.middleCall.arguments (O.centralArgumentExpressions_eval hx.1)
  have hb := (O.centralComposedAnchor_arguments x)
  exact Eq.mpr (congrArg (fun y => y ∈ U.source.room.kernel.domain) (ha.trans hb)) hx.1.1.2

/-- The central source has its own independent argument block and
admission, while the first source call and its full ordinary room remain
unchanged under the coordinate extension.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def centralSourceGraph : RegularGraph a (MixedZeroCentralExtra a S) :=
  terminalSourceArgumentGraph O.firstEndpointStateGraph U.middleCall O.centralArgumentExpressions
    (fun _ _ => O.centralArgumentExpressions_regular) (fun _ hx => O.centralArgumentExpressions_admitted hx)

def centralSourceCalls := terminalAppendedCallFamily O.firstEndpointStateCalls U.middleCall

def centralSourceEquations :=
  terminalSourceArgumentEquations U.middleCall O.centralArgumentExpressions O.firstEndpointStateEquations

theorem centralSourceEquations_finite {z : Space (a+MixedZeroCentralExtra a S)}
    (hz : z ∈ O.centralSourceGraph.ambient) :
    ∀ j, (O.centralSourceEquations j).RegularAt z ∧
      (O.centralSourceEquations j).eval z = O.centralSourceGraph.equation z j :=
  terminalSourceArgumentEquations_finite O.firstEndpointStateGraph U.middleCall O.centralArgumentExpressions
    _ _ O.firstEndpointStateEquations (fun _ hy => O.firstEndpointStateEquations_finite hy) z hz

theorem centralSourceGraph_calls {z : Space (a+MixedZeroCentralExtra a S)}
    (hz : z ∈ O.centralSourceGraph.ambient) :
    ∀ j, (O.centralSourceCalls j).arguments z ∈ (O.centralSourceCalls j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted O.firstEndpointStateGraph U.middleCall O.centralArgumentExpressions
    _ _ (fun _ hy => O.firstEndpointStateGraph_calls hy) z hz

theorem centralSourceGraph_anchor {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S)
      (Fin.append x (O.centralSourceGraph.branch x)) = O.centralComposedAnchor x := by
  have hb : O.centralSourceGraph.branch x = Fin.append (O.firstEndpointStateGraph.branch x)
      (fun j => (O.centralArgumentExpressions j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedZeroCentralExtra a S) =>
    terminalExtensionNewProjection a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S)
      (Fin.append x v)) hb).trans ((terminalExtensionNewProjection_append x _ _).trans (O.centralArgumentExpressions_eval hx))

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
