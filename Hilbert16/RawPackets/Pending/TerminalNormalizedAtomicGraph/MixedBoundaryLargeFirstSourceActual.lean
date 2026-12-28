import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointCopy
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The same first-source library and room on the actual argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

theorem firstSourceExpressions_actual (full : O.FullComposition) (n : ℕ) :
    (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) =
      T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) true := by
  have hl := F.leftArguments_original
    (x := T.originalPoint (B.subsequence (O.subsequence n))) (T.selection.admitted _)
  exact (O.firstSourceArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
    ((congrArg (mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom true) T.normalization B.cutData.cut
      (O.operation (true,true)).operation) hl).trans (full.1.2.1 n true).2.2.1)

theorem firstSourceGraph_actual_arguments (full : O.FullComposition) (n : ℕ) :
    terminalExtensionNewProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))) =
      T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) true := by
  change terminalExtensionNewProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
    (Fin.append _ (Fin.append _ (fun j => (O.firstSourceArgumentExpressions j).eval _))) = _
  rw [terminalExtensionNewProjection_append]
  exact O.firstSourceExpressions_actual full n

theorem firstSourceGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.firstSourceCalls j).primitive.library :=
  terminalSourceArgumentGraph_sources (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+MixedOriginalArity D.spec)))
    (T.source true).call (fun j => j.elim0) (T.source true).primitive_sources

theorem firstSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstSourceCalls j)
      (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.firstSourceEntryGraph
    (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+MixedOriginalArity D.spec))) (T.source true).call
    O.firstSourceArgumentExpressions _ _
    (fun n => T.originalPoint (B.subsequence (O.subsequence n))) (fun j => j.elim0)
  have heq : (fun n j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) =
      (fun n => T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) true) := by
    funext n
    exact O.firstSourceExpressions_actual full n
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedIntegerArity D.spec) =>
    Nonempty (TerminalCallSequenceRegime (T.source true).call z)) heq) ⟨.large (O.room true)⟩

def FirstSourceFiniteGraph : Prop :=
  O.firstSourceGraph.base = O.firstFiniteSourceDomain ∧
  IsOpen O.firstFiniteSourceDomain ∧ O.firstFiniteSourceDomain ⊆ O.fullDomain ∧
  (∀ z ∈ O.firstSourceGraph.ambient,
    (∀ j, (O.firstSourceEquations j).RegularAt z ∧
      (O.firstSourceEquations j).eval z = O.firstSourceGraph.equation z j) ∧
    ∀ j, (O.firstSourceCalls j).arguments z ∈ (O.firstSourceCalls j).primitive.kernel.domain) ∧
  (∀ n, terminalExtensionNewProjection a (2+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
    (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
      (O.firstSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))) =
    T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) true) ∧
  (∀ᶠ n in atTop, T.originalPoint (B.subsequence (O.subsequence n)) ∈ O.firstSourceGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.firstSourceCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstSourceCalls j)
    (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
      (O.firstSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))))

/-- The same actual source library and independent room survive the
finite first-source graph. All ambient calls are admitted, all actual
argument copies agree literally, and a common tail lies on the graph.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem first_source_finite_graph (full : O.FullComposition) : O.FirstSourceFiniteGraph :=
  ⟨rfl,O.firstFiniteSourceDomain_open,inter_subset_left,
    fun _ hz => ⟨O.firstSourceEquations_finite hz,O.firstSourceCalls_admitted hz⟩,
    O.firstSourceGraph_actual_arguments full,O.firstFiniteSourceDomain_actual full,
    O.firstSourceGraph_sources,O.firstSourceGraph_regimes full⟩

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
