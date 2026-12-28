import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointCopy
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The first endpoint transfer as a finite same-source expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedBoundaryFirstSourceExtra (a : ℕ) (S : MixedSpec) :=
  (2+MixedOriginalArity S)+MixedIntegerArity S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def firstSourceEndpointEmbedding (_O : MixedBoundaryLargeSecondaryOperationData B) :
    Fin (MixedOriginalArity D.spec) ↪ Fin (a+MixedBoundaryFirstSourceExtra a D.spec) :=
  (terminalExtensionNewEmbedding a 2 (MixedOriginalArity D.spec)).trans
    (terminalExtensionOldEmbedding a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec))

theorem firstSourceGraph_endpoint {x : Space a} (hx : x ∈ K.domain) :
    (fun j => (Fin.append x (O.firstSourceGraph.branch x)) (O.firstSourceEndpointEmbedding j)) =
      F.leftArguments x := by
  let z := Fin.append x (O.firstSourceGraph.branch x)
  have hp : terminalExtensionOldProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec) z =
      Fin.append x ((F.firstEndpointCopyGraph).branch x) := by
    have hb : O.firstSourceGraph.branch x = Fin.append (O.firstSourceEntryGraph.branch x)
        (fun j => (O.firstSourceArgumentExpressions j).eval (Fin.append x (O.firstSourceEntryGraph.branch x))) := rfl
    exact (congrArg (fun v : Space (MixedBoundaryFirstSourceExtra a D.spec) =>
      terminalExtensionOldProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec) (Fin.append x v)) hb).trans
        (by rw [terminalExtensionOldProjection_append]; rfl)
  exact (congrArg (fun w : Space (a+(2+MixedOriginalArity D.spec)) => fun j => w (terminalExtensionNewEmbedding a 2 (MixedOriginalArity D.spec) j))
    ((terminalExtensionOldEmbedding_projection z).trans hp)).trans
      (F.firstEndpointCopyGraph_point hx)

def firstSourceMiddleExpression (O : MixedBoundaryLargeSecondaryOperationData B) :
    TerminalExpression O.firstSourceCalls :=
  .add (terminalAppendedSourceValue (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+MixedOriginalArity D.spec))) (T.source true).call)
    (.constant F.interior.center)

theorem firstSourceMiddleExpression_regular {z : Space (a+MixedBoundaryFirstSourceExtra a D.spec)}
    (hz : z ∈ O.firstSourceGraph.ambient) : O.firstSourceMiddleExpression.RegularAt z :=
  ⟨(terminalAppendedSourceValue_regular _ (T.source true).call z).mpr hz.2,trivial⟩

theorem firstSourceMiddleExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.firstSourceMiddleExpression.eval (Fin.append x (O.firstSourceGraph.branch x)) =
      mixedIntegerSeriesMiddle D.referenceCertificate (T.fieldRoom true) T.normalization (T.source true) B.cutData.cut
        (O.operation (true,true)).operation (F.leftArguments x) := by
  change (terminalAppendedSourceValue _ _).eval _ + F.interior.center = _
  exact (congrArg (fun u => u+F.interior.center)
    (terminalAppendedSourceValue_eval (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+MixedOriginalArity D.spec))) (T.source true).call _)).trans
      (congrArg (fun y => (T.source true).room.kernel.transfer y+F.interior.center) (O.firstSourceGraph_arguments hx))

def firstEndpointLastExpressions : Fin (MixedOriginalArity D.spec) → TerminalExpression O.firstSourceCalls :=
  mixedSeriesStripExpressions D.referenceCertificate T.normalization O.firstSourceCalls O.firstSourceEndpointEmbedding
    B.cutData.cut false O.firstSourceMiddleExpression

def firstEndpointValueExpression : TerminalExpression O.firstSourceCalls :=
  .analytic (MixedOriginalArity D.spec) (O.operation (true,false)).operation O.firstEndpointLastExpressions

/-- The last ordinary operation reads the same actual source output.
Its tuple is a finite expression in the independently copied endpoint
coordinates and the same source transfer.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem firstEndpointLastExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.firstEndpointLastExpressions j).eval (Fin.append x (O.firstSourceGraph.branch x))) =
      mixedIntegerSeriesRight D.referenceCertificate (T.fieldRoom true) T.normalization (T.source true) B.cutData.cut
        (O.operation (true,true)).operation (F.leftArguments x) := by
  have hp := O.firstSourceGraph_endpoint hx.1.1.1.1
  have hL : (D.referenceCertificate.layout (fun j => (Fin.append x (O.firstSourceGraph.branch x))
      (O.firstSourceEndpointEmbedding j))).1 ≠ 0 := by rw [hp]; exact O.firstEndpoint_length hx
  exact (mixedSeriesStripExpressions_eval D.referenceCertificate T.normalization O.firstSourceCalls O.firstSourceEndpointEmbedding
    B.cutData.cut false O.firstSourceMiddleExpression _ hL).trans
      (congrArg₂ (fun y u => mixedEndpointArguments D.referenceCertificate
        (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout y).1) false y u) hp (O.firstSourceMiddleExpression_eval hx))

theorem firstEndpointValueExpression_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    O.firstEndpointValueExpression.eval (Fin.append x (O.firstSourceGraph.branch x)) = O.fullFirstValue x :=
  congrArg (O.operation (true,false)).operation.value (O.firstEndpointLastExpressions_eval hx)

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
