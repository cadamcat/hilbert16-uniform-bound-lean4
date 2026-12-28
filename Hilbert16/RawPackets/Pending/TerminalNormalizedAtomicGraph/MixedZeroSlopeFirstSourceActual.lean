import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The same first-source library and room on the actual argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

theorem firstSourceExpressions_actual (full : O.FullComposition) (n : ℕ) :
    (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) =
      D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) true := by
  have hl := mixedUndampedLeftArguments_original C U
    (x := D.originalPoint (T.subsequence (O.subsequence n))) (D.selection.admitted _)
  exact (O.firstSourceArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
    ((congrArg (mixedIntegerSeriesArguments C (D.fieldRoom true) D.normalization T.cutData.cut
      (O.operation (true,true)).operation) hl).trans (full.1.2.1 n true).2.2.1)

theorem firstSourceGraph_actual_arguments (full : O.FullComposition) (n : ℕ) :
    terminalExtensionNewProjection a (2+a) (MixedIntegerArity S)
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))) =
      D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) true := by
  change terminalExtensionNewProjection a (2+a) (MixedIntegerArity S)
    (Fin.append _ (Fin.append _ (fun j => (O.firstSourceArgumentExpressions j).eval _))) = _
  rw [terminalExtensionNewProjection_append]
  exact O.firstSourceExpressions_actual full n

theorem firstSourceGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.firstSourceCalls j).primitive.library :=
  terminalSourceArgumentGraph_sources (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+a)))
    (D.source true).call (fun j => j.elim0) (D.source true).primitive_sources

theorem firstSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstSourceCalls j)
      (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.firstSourceEntryGraph
    (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+a))) (D.source true).call
    O.firstSourceArgumentExpressions _ _
    (fun n => D.originalPoint (T.subsequence (O.subsequence n))) (fun j => j.elim0)
  have heq : (fun n j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) =
      (fun n => D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) true) := by
    funext n
    exact O.firstSourceExpressions_actual full n
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedIntegerArity S) =>
    Nonempty (TerminalCallSequenceRegime (D.source true).call z)) heq) ⟨.large (O.room true)⟩

def FirstSourceFiniteGraph : Prop :=
  O.firstSourceGraph.base = O.firstFiniteSourceDomain ∧
  IsOpen O.firstFiniteSourceDomain ∧ O.firstFiniteSourceDomain ⊆ O.fullDomain ∧
  (∀ z ∈ O.firstSourceGraph.ambient,
    (∀ j, (O.firstSourceEquations j).RegularAt z ∧
      (O.firstSourceEquations j).eval z = O.firstSourceGraph.equation z j) ∧
    ∀ j, (O.firstSourceCalls j).arguments z ∈ (O.firstSourceCalls j).primitive.kernel.domain) ∧
  (∀ n, terminalExtensionNewProjection a (2+a) (MixedIntegerArity S)
    (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.firstSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))) =
    D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) true) ∧
  (∀ᶠ n in atTop, D.originalPoint (T.subsequence (O.subsequence n)) ∈ O.firstSourceGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.firstSourceCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstSourceCalls j)
    (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.firstSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))))

/-- The same actual source library and independent room survive the
finite first-source graph. All ambient calls are admitted, all actual
argument copies agree literally, and a common tail lies on the graph.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem first_source_finite_graph (full : O.FullComposition) : O.FirstSourceFiniteGraph :=
  ⟨rfl,O.firstFiniteSourceDomain_open,inter_subset_left,
    fun _ hz => ⟨O.firstSourceEquations_finite hz,O.firstSourceCalls_admitted hz⟩,
    O.firstSourceGraph_actual_arguments full,O.firstFiniteSourceDomain_actual full,
    O.firstSourceGraph_sources,O.firstSourceGraph_regimes full⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
