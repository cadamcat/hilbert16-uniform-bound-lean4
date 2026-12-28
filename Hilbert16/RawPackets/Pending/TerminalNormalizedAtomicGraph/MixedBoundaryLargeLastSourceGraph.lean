import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceExpressions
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Three actual source calls on an independently admitted finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedBoundaryLargeLastSourceExtra (a : ℕ) (S : MixedSpec) :=
  (MixedBoundaryLargeCentralExtra a S+MixedOriginalArity S)+MixedIntegerArity S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def lastSourceEntryGraph : RegularGraph a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) :=
  terminalRegularGraphWithin
    (terminalRegularGraphOn O.lastEndpointGraph O.lastFiniteSourceDomain O.lastFiniteSourceDomain_open
      (fun _ hx => hx.1))
    (⋂ j, {z | (O.lastSourceArgumentExpressions j).RegularAt z})
    (isOpen_iInter_of_finite fun j => terminalExpression_regular_open (O.lastSourceArgumentExpressions j))
    (fun _ hx => mem_iInter.mpr (O.lastSourceArgumentExpressions_regular hx))

theorem lastSourceEntryGraph_regular {z : Space (a+(MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec))}
    (hz : z ∈ O.lastSourceEntryGraph.ambient) : ∀ j, (O.lastSourceArgumentExpressions j).RegularAt z :=
  mem_iInter.mp hz.2

theorem lastSourceEntryGraph_admitted {x : Space a} (hx : x ∈ O.lastSourceEntryGraph.base) :
    (T.source false).call.arguments (fun j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append x (O.lastSourceEntryGraph.branch x))) ∈ (T.source false).call.primitive.kernel.domain := by
  change (fun j => (O.lastSourceArgumentExpressions j).eval
    (Fin.append x (O.lastEndpointGraph.branch x))) ∈ (T.source false).room.kernel.domain
  rw [O.lastSourceArgumentExpressions_eval hx.1.1]
  exact (O.lastEndpoint_admitted hx.1.1).1.2

/-- The third source reads its own independent argument block. All three
calls are admitted on the full ambient domain; the previous two calls,
equations and ordinary rooms are preserved.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def lastSourceGraph : RegularGraph a (MixedBoundaryLargeLastSourceExtra a D.spec) :=
  terminalSourceArgumentGraph O.lastSourceEntryGraph (T.source false).call O.lastSourceArgumentExpressions
    (fun _ hz => O.lastSourceEntryGraph_regular hz) (fun _ hx => O.lastSourceEntryGraph_admitted hx)

def lastSourceCalls := terminalAppendedCallFamily O.lastEndpointCalls (T.source false).call

def lastSourceEquations :=
  terminalSourceArgumentEquations (T.source false).call O.lastSourceArgumentExpressions O.lastEndpointEquations

theorem lastSourceEquations_finite {z : Space (a+MixedBoundaryLargeLastSourceExtra a D.spec)}
    (hz : z ∈ O.lastSourceGraph.ambient) :
    ∀ j, (O.lastSourceEquations j).RegularAt z ∧
      (O.lastSourceEquations j).eval z = O.lastSourceGraph.equation z j :=
  terminalSourceArgumentEquations_finite O.lastSourceEntryGraph (T.source false).call
    O.lastSourceArgumentExpressions _ _ O.lastEndpointEquations
    (fun _ hy => O.lastEndpointEquations_finite hy.1) z hz

theorem lastSourceGraph_calls {z : Space (a+MixedBoundaryLargeLastSourceExtra a D.spec)}
    (hz : z ∈ O.lastSourceGraph.ambient) :
    ∀ j, (O.lastSourceCalls j).arguments z ∈ (O.lastSourceCalls j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted O.lastSourceEntryGraph (T.source false).call
    O.lastSourceArgumentExpressions _ _ (fun _ hy => O.lastEndpointGraph_calls hy.1) z hz

theorem lastSourceGraph_old (x : Space a) :
    terminalExtensionOldProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append x (O.lastSourceGraph.branch x)) = Fin.append x (O.lastEndpointGraph.branch x) := by
  have hb : O.lastSourceGraph.branch x = Fin.append (O.lastSourceEntryGraph.branch x)
      (fun j => (O.lastSourceArgumentExpressions j).eval (Fin.append x (O.lastSourceEntryGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedBoundaryLargeLastSourceExtra a D.spec) =>
    terminalExtensionOldProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append x v)) hb).trans (terminalExtensionOldProjection_append x _ _)

theorem lastSourceGraph_arguments {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append x (O.lastSourceGraph.branch x)) =
      mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom false) T.normalization B.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  have hb : O.lastSourceGraph.branch x = Fin.append (O.lastSourceEntryGraph.branch x)
      (fun j => (O.lastSourceArgumentExpressions j).eval (Fin.append x (O.lastSourceEntryGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedBoundaryLargeLastSourceExtra a D.spec) =>
    terminalExtensionNewProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append x v)) hb).trans
        ((terminalExtensionNewProjection_append x _ _).trans (O.lastSourceArgumentExpressions_eval hx))

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
