import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdmittedSourceBase
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstEndpointCopyGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The first same-source call has an independent admitted argument block -/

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

def firstSourceEntryGraph : RegularGraph a (2+a) :=
  terminalRegularGraphExpressionsWithin (mixedFirstEndpointCopyGraph C U.cut)
    O.firstSourceArgumentExpressions O.firstFiniteSourceDomain O.firstFiniteSourceDomain_open
    (fun _ hx => hx.1.1.1.1.1) (fun _ hx => O.firstSourceArgumentExpressions_regular hx)

theorem firstSourceEntryGraph_regular {z : Space (a+(2+a))} (hz : z ∈ O.firstSourceEntryGraph.ambient) :
    ∀ j, (O.firstSourceArgumentExpressions j).RegularAt z := mem_iInter.mp hz.2

theorem firstSourceEntryGraph_admitted {x : Space a} (hx : x ∈ O.firstSourceEntryGraph.base) :
    (D.source true).call.arguments (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append x (O.firstSourceEntryGraph.branch x))) ∈ (D.source true).call.primitive.kernel.domain := by
  change (fun j => (O.firstSourceArgumentExpressions j).eval
    (Fin.append x ((mixedFirstEndpointCopyGraph C U.cut).branch x))) ∈ (D.source true).room.kernel.domain
  rw [O.firstSourceArgumentExpressions_eval hx.1]
  exact (O.firstEndpoint_admitted hx.1).1.2

/-- The endpoint and source argument blocks are independent on the
ambient domain. The same canonical source is admitted throughout that
domain, with its full ordinary tuple retained.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def firstSourceGraph : RegularGraph a ((2+a)+MixedIntegerArity S) :=
  terminalSourceArgumentGraph O.firstSourceEntryGraph (D.source true).call
    O.firstSourceArgumentExpressions (fun _ hz => O.firstSourceEntryGraph_regular hz)
    (fun _ hx => O.firstSourceEntryGraph_admitted hx)

abbrev firstSourceCalls (_O : MixedZeroSlopeSecondaryOperationData T) :=
  terminalAppendedCallFamily (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+a))) (D.source true).call

def firstSourceEquations :=
  terminalSourceArgumentEquations (D.source true).call O.firstSourceArgumentExpressions
    (mixedFirstEndpointCopyEquations C U.cut)

theorem firstSourceEquations_finite {z : Space (a+((2+a)+MixedIntegerArity S))}
    (hz : z ∈ O.firstSourceGraph.ambient) :
    ∀ j, (O.firstSourceEquations j).RegularAt z ∧
      (O.firstSourceEquations j).eval z = O.firstSourceGraph.equation z j :=
  terminalSourceArgumentEquations_finite O.firstSourceEntryGraph (D.source true).call
    O.firstSourceArgumentExpressions _ _ (mixedFirstEndpointCopyEquations C U.cut)
    (fun _ hy => mixedFirstEndpointCopyEquations_finite C U.cut hy.1) z hz

theorem firstSourceCalls_admitted {z : Space (a+((2+a)+MixedIntegerArity S))}
    (hz : z ∈ O.firstSourceGraph.ambient) :
    ∀ j, (O.firstSourceCalls j).arguments z ∈ (O.firstSourceCalls j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted O.firstSourceEntryGraph (D.source true).call
    O.firstSourceArgumentExpressions _ _ (fun _ _ j => j.elim0) z hz

theorem firstSourceGraph_arguments {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (2+a) (MixedIntegerArity S)
      (Fin.append x (O.firstSourceGraph.branch x)) =
      mixedIntegerSeriesArguments C (D.fieldRoom true) D.normalization T.cutData.cut
        (O.operation (true,true)).operation (mixedUndampedLeftArguments C U.cut x) := by
  change terminalExtensionNewProjection a (2+a) (MixedIntegerArity S)
    (Fin.append x (Fin.append (O.firstSourceEntryGraph.branch x)
      (fun j => (O.firstSourceArgumentExpressions j).eval (Fin.append x (O.firstSourceEntryGraph.branch x))))) = _
  rw [terminalExtensionNewProjection_append]
  exact O.firstSourceArgumentExpressions_eval hx

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
