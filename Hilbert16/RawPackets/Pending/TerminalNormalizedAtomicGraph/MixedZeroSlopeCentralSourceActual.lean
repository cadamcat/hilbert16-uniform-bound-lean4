import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The same central source library and independent room on the two-call graph -/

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

theorem centralComposedAnchor_original (full : O.FullComposition) {x : Space a} (hx : x ∈ O.fullDomain) :
    O.centralComposedAnchor x = mixedUndampedMiddleAnchor C U.cut D.selection.swapped x :=
  congrArg (Fin.append (Fin.append x ((mixedAuxiliaryGraph C D.selection.swapped).branch x)))
    (full.2.2.2.1 x hx).2.1

theorem centralSourceGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.centralSourceCalls j).primitive.library :=
  terminalSourceArgumentGraph_sources O.firstEndpointStateCalls U.middleCall
    O.firstEndpointStateGraph_sources U.source.primitive_sources

theorem centralSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.centralSourceCalls j)
      (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.centralSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.firstEndpointStateGraph O.firstEndpointStateCalls
    U.middleCall O.centralArgumentExpressions _ _
    (fun n => D.originalPoint (T.subsequence (O.subsequence n))) (O.firstEndpointStateGraph_regimes full)
  have heq : (fun n j => (O.centralArgumentExpressions j).eval
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstEndpointStateGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) =
      (fun n => mixedUndampedMiddleAnchor C U.cut D.selection.swapped
        (D.originalPoint (T.subsequence (O.subsequence n)))) := by
    funext n
    exact (O.centralArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
      (O.centralComposedAnchor_original full (full.2.2.2.2.2 n))
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedUndampedAnchorArity a S) =>
    Nonempty (TerminalCallSequenceRegime U.middleCall z)) heq) ⟨.large O.middleRoom⟩

def CentralFiniteGraph : Prop :=
  O.centralSourceGraph.base = O.firstFiniteSourceDomain ∧
  (∀ z ∈ O.centralSourceGraph.ambient,
    (∀ j, (O.centralSourceEquations j).RegularAt z ∧
      (O.centralSourceEquations j).eval z = O.centralSourceGraph.equation z j) ∧
    ∀ j, (O.centralSourceCalls j).arguments z ∈ (O.centralSourceCalls j).primitive.kernel.domain) ∧
  (∀ x ∈ O.fullDomain,
    terminalExtensionNewProjection a (MixedFirstSourceExtra a S+1) (MixedUndampedAnchorArity a S)
      (Fin.append x (O.centralSourceGraph.branch x)) = mixedUndampedMiddleAnchor C U.cut D.selection.swapped x) ∧
  (∀ᶠ n in atTop, D.originalPoint (T.subsequence (O.subsequence n)) ∈ O.centralSourceGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.centralSourceCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.centralSourceCalls j)
    (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.centralSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))))

/-- Both actual sources have independent admissions on the same finite
ambient graph. The central anchor keeps the actual old and auxiliary
coordinates, library and room, together with the first source regime.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem central_finite_graph (full : O.FullComposition) : O.CentralFiniteGraph :=
  ⟨rfl,fun _ hz => ⟨O.centralSourceEquations_finite hz,O.centralSourceGraph_calls hz⟩,
    fun _ hx => (O.centralSourceGraph_anchor hx).trans (O.centralComposedAnchor_original full hx),
    O.firstFiniteSourceDomain_actual full,O.centralSourceGraph_sources,O.centralSourceGraph_regimes full⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
