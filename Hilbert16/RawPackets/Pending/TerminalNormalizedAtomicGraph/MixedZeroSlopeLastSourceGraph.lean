import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Three actual source calls on an independently admitted finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedZeroLastSourceExtra (a : ℕ) (S : MixedSpec) :=
  (MixedZeroCentralExtra a S+a)+MixedIntegerArity S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def lastSourceEntryGraph : RegularGraph a (MixedZeroCentralExtra a S+a) :=
  terminalRegularGraphWithin
    (terminalRegularGraphOn O.lastEndpointGraph O.lastFiniteSourceDomain O.lastFiniteSourceDomain_open
      (fun _ hx => hx.1))
    (⋂ j, {z | (O.lastSourceArgumentExpressions j).RegularAt z})
    (isOpen_iInter_of_finite fun j => terminalExpression_regular_open (O.lastSourceArgumentExpressions j))
    (fun _ hx => mem_iInter.mpr (O.lastSourceArgumentExpressions_regular hx))

theorem lastSourceEntryGraph_regular {z : Space (a+(MixedZeroCentralExtra a S+a))}
    (hz : z ∈ O.lastSourceEntryGraph.ambient) : ∀ j, (O.lastSourceArgumentExpressions j).RegularAt z :=
  mem_iInter.mp hz.2

theorem lastSourceEntryGraph_admitted {x : Space a} (hx : x ∈ O.lastSourceEntryGraph.base) :
    (D.source false).call.arguments (fun j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append x (O.lastSourceEntryGraph.branch x))) ∈ (D.source false).call.primitive.kernel.domain := by
  change (fun j => (O.lastSourceArgumentExpressions j).eval
    (Fin.append x (O.lastEndpointGraph.branch x))) ∈ (D.source false).room.kernel.domain
  rw [O.lastSourceArgumentExpressions_eval hx.1.1]
  exact (O.lastEndpoint_admitted hx.1.1).1.2

/-- The third source reads its own independent argument block. All three
calls are admitted on the full ambient domain; the previous two calls,
equations and ordinary rooms are preserved.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def lastSourceGraph : RegularGraph a (MixedZeroLastSourceExtra a S) :=
  terminalSourceArgumentGraph O.lastSourceEntryGraph (D.source false).call O.lastSourceArgumentExpressions
    (fun _ hz => O.lastSourceEntryGraph_regular hz) (fun _ hx => O.lastSourceEntryGraph_admitted hx)

def lastSourceCalls := terminalAppendedCallFamily O.lastEndpointCalls (D.source false).call

def lastSourceEquations :=
  terminalSourceArgumentEquations (D.source false).call O.lastSourceArgumentExpressions O.lastEndpointEquations

theorem lastSourceEquations_finite {z : Space (a+MixedZeroLastSourceExtra a S)}
    (hz : z ∈ O.lastSourceGraph.ambient) :
    ∀ j, (O.lastSourceEquations j).RegularAt z ∧
      (O.lastSourceEquations j).eval z = O.lastSourceGraph.equation z j :=
  terminalSourceArgumentEquations_finite O.lastSourceEntryGraph (D.source false).call
    O.lastSourceArgumentExpressions _ _ O.lastEndpointEquations
    (fun _ hy => O.lastEndpointEquations_finite hy.1) z hz

theorem lastSourceGraph_calls {z : Space (a+MixedZeroLastSourceExtra a S)}
    (hz : z ∈ O.lastSourceGraph.ambient) :
    ∀ j, (O.lastSourceCalls j).arguments z ∈ (O.lastSourceCalls j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted O.lastSourceEntryGraph (D.source false).call
    O.lastSourceArgumentExpressions _ _ (fun _ hy => O.lastEndpointGraph_calls hy.1) z hz

theorem lastSourceGraph_old (x : Space a) :
    terminalExtensionOldProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
      (Fin.append x (O.lastSourceGraph.branch x)) = Fin.append x (O.lastEndpointGraph.branch x) := by
  have hb : O.lastSourceGraph.branch x = Fin.append (O.lastSourceEntryGraph.branch x)
      (fun j => (O.lastSourceArgumentExpressions j).eval (Fin.append x (O.lastSourceEntryGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedZeroLastSourceExtra a S) =>
    terminalExtensionOldProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
      (Fin.append x v)) hb).trans (terminalExtensionOldProjection_append x _ _)

theorem lastSourceGraph_arguments {x : Space a} (hx : x ∈ O.fullDomain) :
    terminalExtensionNewProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
      (Fin.append x (O.lastSourceGraph.branch x)) =
      mixedIntegerSeriesArguments C (D.fieldRoom false) D.normalization T.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x) := by
  have hb : O.lastSourceGraph.branch x = Fin.append (O.lastSourceEntryGraph.branch x)
      (fun j => (O.lastSourceArgumentExpressions j).eval (Fin.append x (O.lastSourceEntryGraph.branch x))) := rfl
  exact (congrArg (fun v : Space (MixedZeroLastSourceExtra a S) =>
    terminalExtensionNewProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
      (Fin.append x v)) hb).trans
        ((terminalExtensionNewProjection_append x _ _).trans (O.lastSourceArgumentExpressions_eval hx))

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
