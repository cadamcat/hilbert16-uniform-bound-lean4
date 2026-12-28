import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceGraph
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
/-! # The same three source libraries and independent rooms on the final graph -/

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

theorem lastSourceExpressions_actual (full : O.FullComposition) (n : ℕ) :
    (fun j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.lastSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) =
      D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) false := by
  have hp : O.fullRightArguments (D.originalPoint (T.subsequence (O.subsequence n))) =
      D.endpointPoint (T.subsequence (O.subsequence n)) false :=
    (full.2.2.2.1 _ (full.2.2.2.2.2 n)).2.2.2.1
  exact (O.lastSourceArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
    ((congrArg (mixedIntegerSeriesArguments C (D.fieldRoom false) D.normalization T.cutData.cut
      (O.operation (false,true)).operation) hp).trans (full.1.2.1 n false).2.2.1)

theorem lastSourceGraph_actual_arguments (full : O.FullComposition) (n : ℕ) :
    terminalExtensionNewProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.lastSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))) =
      D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) false := by
  have hb : O.lastSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))) =
      Fin.append (O.lastSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))
        (fun j => (O.lastSourceArgumentExpressions j).eval
          (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
            (O.lastSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := rfl
  exact (congrArg (fun v : Space (MixedZeroLastSourceExtra a S) =>
    terminalExtensionNewProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n))) v)) hb).trans
        ((terminalExtensionNewProjection_append _ _ _).trans (O.lastSourceExpressions_actual full n))

theorem lastSourceGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.lastSourceCalls j).primitive.library :=
  terminalSourceArgumentGraph_sources O.lastEndpointCalls (D.source false).call
    O.lastEndpointGraph_sources (D.source false).primitive_sources

theorem lastSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.lastSourceCalls j)
      (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.lastSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.lastSourceEntryGraph O.lastEndpointCalls (D.source false).call
    O.lastSourceArgumentExpressions _ _
    (fun n => D.originalPoint (T.subsequence (O.subsequence n))) (O.lastEndpointGraph_regimes full)
  have heq : (fun n j => (O.lastSourceArgumentExpressions j).eval
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.lastSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) =
      (fun n => D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) false) := by
    funext n
    exact O.lastSourceExpressions_actual full n
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedIntegerArity S) =>
    Nonempty (TerminalCallSequenceRegime (D.source false).call z)) heq) ⟨.large (O.room false)⟩

def LastSourceFiniteGraph : Prop :=
  O.lastSourceGraph.base = O.lastFiniteSourceDomain ∧ IsOpen O.lastFiniteSourceDomain ∧
  O.lastFiniteSourceDomain ⊆ O.fullDomain ∧
  (∀ z ∈ O.lastSourceGraph.ambient,
    (∀ j, (O.lastSourceEquations j).RegularAt z ∧
      (O.lastSourceEquations j).eval z = O.lastSourceGraph.equation z j) ∧
    ∀ j, (O.lastSourceCalls j).arguments z ∈ (O.lastSourceCalls j).primitive.kernel.domain) ∧
  (∀ x ∈ O.fullDomain,
    terminalExtensionNewProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
      (Fin.append x (O.lastSourceGraph.branch x)) =
      mixedIntegerSeriesArguments C (D.fieldRoom false) D.normalization T.cutData.cut
        (O.operation (false,true)).operation (O.fullRightArguments x)) ∧
  (∀ n, terminalExtensionNewProjection a (MixedZeroCentralExtra a S+a) (MixedIntegerArity S)
    (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.lastSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))) =
    D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) false) ∧
  (∀ᶠ n in atTop, D.originalPoint (T.subsequence (O.subsequence n)) ∈ O.lastSourceGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.lastSourceCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.lastSourceCalls j)
    (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.lastSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))))

/-- All three actual sources retain their canonical libraries and
independent rooms on one finite graph. Its new arguments agree with the
old final endpoint formula on every old point in the open full domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem last_source_finite_graph (full : O.FullComposition) : O.LastSourceFiniteGraph :=
  ⟨rfl,O.lastFiniteSourceDomain_open,fun _ hx => hx.1.1,
    fun _ hz => ⟨O.lastSourceEquations_finite hz,O.lastSourceGraph_calls hz⟩,
    fun _ hx => O.lastSourceGraph_arguments hx,O.lastSourceGraph_actual_arguments full,
    O.lastFiniteSourceDomain_actual full,O.lastSourceGraph_sources,O.lastSourceGraph_regimes full⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
