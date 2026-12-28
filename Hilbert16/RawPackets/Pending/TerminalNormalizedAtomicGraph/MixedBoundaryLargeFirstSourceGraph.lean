import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdmittedSourceBase
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointCopy
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceExpressions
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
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
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def firstSourceEntryGraph : RegularGraph a (2+MixedOriginalArity D.spec) :=
  terminalRegularGraphExpressionsWithin (F.firstEndpointCopyGraph)
    O.firstSourceArgumentExpressions O.firstFiniteSourceDomain O.firstFiniteSourceDomain_open
    (fun _ hx => hx.1.1.1.1.1) (fun _ hx => O.firstSourceArgumentExpressions_regular hx)

theorem firstSourceEntryGraph_regular {z : Space (a+(2+MixedOriginalArity D.spec))} (hz : z ∈ O.firstSourceEntryGraph.ambient) :
    ∀ j, (O.firstSourceArgumentExpressions j).RegularAt z := mem_iInter.mp hz.2

theorem firstSourceEntryGraph_admitted {x : Space a} (hx : x ∈ O.firstSourceEntryGraph.base) :
    (T.source true).call.arguments (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append x (O.firstSourceEntryGraph.branch x))) ∈ (T.source true).call.primitive.kernel.domain := by
  change (fun j => (O.firstSourceArgumentExpressions j).eval
    (Fin.append x ((F.firstEndpointCopyGraph).branch x))) ∈ (T.source true).room.kernel.domain
  rw [O.firstSourceArgumentExpressions_eval hx.1]
  exact (O.firstEndpoint_admitted hx.1).1.2

/-- The endpoint and source argument blocks are independent on the
ambient domain. The same canonical source is admitted throughout that
domain, with its full ordinary tuple retained.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def firstSourceGraph : RegularGraph a ((2+MixedOriginalArity D.spec)+MixedIntegerArity D.spec) :=
  terminalSourceArgumentGraph O.firstSourceEntryGraph (T.source true).call
    O.firstSourceArgumentExpressions (fun _ hz => O.firstSourceEntryGraph_regular hz)
    (fun _ hx => O.firstSourceEntryGraph_admitted hx)

abbrev firstSourceCalls (_O : MixedBoundaryLargeSecondaryOperationData B) :=
  terminalAppendedCallFamily (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+MixedOriginalArity D.spec))) (T.source true).call

def firstSourceEquations :=
  terminalSourceArgumentEquations (T.source true).call O.firstSourceArgumentExpressions
    (F.firstEndpointCopyEquations)

theorem firstSourceEquations_finite {z : Space (a+((2+MixedOriginalArity D.spec)+MixedIntegerArity D.spec))}
    (hz : z ∈ O.firstSourceGraph.ambient) :
    ∀ j, (O.firstSourceEquations j).RegularAt z ∧
      (O.firstSourceEquations j).eval z = O.firstSourceGraph.equation z j :=
  terminalSourceArgumentEquations_finite O.firstSourceEntryGraph (T.source true).call
    O.firstSourceArgumentExpressions _ _ (F.firstEndpointCopyEquations)
    (fun _ hy => F.firstEndpointCopyEquations_finite hy.1) z hz

theorem firstSourceCalls_admitted {z : Space (a+((2+MixedOriginalArity D.spec)+MixedIntegerArity D.spec))}
    (hz : z ∈ O.firstSourceGraph.ambient) :
    ∀ j, (O.firstSourceCalls j).arguments z ∈ (O.firstSourceCalls j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted O.firstSourceEntryGraph (T.source true).call
    O.firstSourceArgumentExpressions _ _ (fun _ _ j => j.elim0) z hz

theorem firstSourceGraph_arguments {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append x (O.firstSourceGraph.branch x)) =
      mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom true) T.normalization B.cutData.cut
        (O.operation (true,true)).operation (F.leftArguments x) := by
  change terminalExtensionNewProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
    (Fin.append x (Fin.append (O.firstSourceEntryGraph.branch x)
      (fun j => (O.firstSourceArgumentExpressions j).eval (Fin.append x (O.firstSourceEntryGraph.branch x))))) = _
  rw [terminalExtensionNewProjection_append]
  exact O.firstSourceArgumentExpressions_eval hx

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
