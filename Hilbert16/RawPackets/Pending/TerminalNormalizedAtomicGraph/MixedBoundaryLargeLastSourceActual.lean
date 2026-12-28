import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceGraph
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
/-! # The same three source libraries and independent rooms on the final graph -/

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

theorem lastSourceExpressions_actual (full : O.FullComposition) (n : ℕ) :
    (fun j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.lastSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) =
      T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) false := by
  have hp : O.fullRightArguments (T.originalPoint (B.subsequence (O.subsequence n))) =
      T.endpointPoint (B.subsequence (O.subsequence n)) false :=
    (full.2.2.2.1 _ (full.2.2.2.2.2 n)).2.2.2.1
  exact (O.lastSourceArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
    ((congrArg (mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom false) T.normalization B.cutData.cut
      (O.operation (false,true)).operation) hp).trans (full.1.2.1 n false).2.2.1)

theorem lastSourceGraph_actual_arguments (full : O.FullComposition) (n : ℕ) :
    terminalExtensionNewProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.lastSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))) =
      T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) false := by
  have hb : O.lastSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))) =
      Fin.append (O.lastSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))
        (fun j => (O.lastSourceArgumentExpressions j).eval
          (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
            (O.lastSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) := rfl
  exact (congrArg (fun v : Space (MixedBoundaryLargeLastSourceExtra a D.spec) =>
    terminalExtensionNewProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n))) v)) hb).trans
        ((terminalExtensionNewProjection_append _ _ _).trans (O.lastSourceExpressions_actual full n))

theorem lastSourceGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.lastSourceCalls j).primitive.library :=
  terminalSourceArgumentGraph_sources O.lastEndpointCalls (T.source false).call
    O.lastEndpointGraph_sources (T.source false).primitive_sources

theorem lastSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.lastSourceCalls j)
      (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.lastSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.lastSourceEntryGraph O.lastEndpointCalls (T.source false).call
    O.lastSourceArgumentExpressions _ _
    (fun n => T.originalPoint (B.subsequence (O.subsequence n))) (O.lastEndpointGraph_regimes full)
  have heq : (fun n j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.lastSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) =
      (fun n => T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) false) := by
    funext n
    exact O.lastSourceExpressions_actual full n
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedIntegerArity D.spec) =>
    Nonempty (TerminalCallSequenceRegime (T.source false).call z)) heq) ⟨.large (O.room false)⟩

def LastSourceFiniteGraph : Prop :=
  O.lastSourceGraph.base = O.lastFiniteSourceDomain ∧ IsOpen O.lastFiniteSourceDomain ∧
  O.lastFiniteSourceDomain ⊆ O.fullDomain ∧
  (∀ z ∈ O.lastSourceGraph.ambient,
    (∀ j, (O.lastSourceEquations j).RegularAt z ∧
      (O.lastSourceEquations j).eval z = O.lastSourceGraph.equation z j) ∧
    ∀ j, (O.lastSourceCalls j).arguments z ∈ (O.lastSourceCalls j).primitive.kernel.domain) ∧
  (∀ x ∈ O.fullDomain,
    terminalExtensionNewProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
      (Fin.append x (O.lastSourceGraph.branch x)) =
      mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom false) T.normalization B.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x)) ∧
  (∀ n, terminalExtensionNewProjection a (MixedBoundaryLargeCentralExtra a D.spec+MixedOriginalArity D.spec) (MixedIntegerArity D.spec)
    (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
      (O.lastSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))) =
    T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) false) ∧
  (∀ᶠ n in atTop, T.originalPoint (B.subsequence (O.subsequence n)) ∈ O.lastSourceGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.lastSourceCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.lastSourceCalls j)
    (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
      (O.lastSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))))

/-- All three actual sources retain their canonical libraries and
independent rooms on one finite graph. Its new arguments agree with the
old final endpoint formula on every old point in the open full domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem last_source_finite_graph (full : O.FullComposition) : O.LastSourceFiniteGraph :=
  ⟨rfl,O.lastFiniteSourceDomain_open,fun _ hx => hx.1.1,
    fun _ hz => ⟨O.lastSourceEquations_finite hz,O.lastSourceGraph_calls hz⟩,
    fun _ hx => O.lastSourceGraph_arguments hx,O.lastSourceGraph_actual_arguments full,
    O.lastFiniteSourceDomain_actual full,O.lastSourceGraph_sources,O.lastSourceGraph_regimes full⟩

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
