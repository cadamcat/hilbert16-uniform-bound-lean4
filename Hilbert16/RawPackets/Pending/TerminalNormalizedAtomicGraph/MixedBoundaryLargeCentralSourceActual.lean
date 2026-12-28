import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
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
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData


theorem centralComposedAnchor_original (full : O.FullComposition) {x : Space a} (hx : x ∈ O.fullDomain) :
    O.centralComposedAnchor x = F.middleAnchor x :=
  congrArg (Fin.append (Fin.append x ((D.largeAuxiliaryGraph).branch x)))
    (full.2.2.2.1 x hx).2.1

theorem centralSourceGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.centralSourceCalls j).primitive.library :=
  terminalSourceArgumentGraph_sources O.firstEndpointStateCalls F.middleCall
    O.firstEndpointStateGraph_sources F.source.primitive_sources

theorem centralSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.centralSourceCalls j)
      (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.centralSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.firstEndpointStateGraph O.firstEndpointStateCalls
    F.middleCall O.centralArgumentExpressions _ _
    (fun n => T.originalPoint (B.subsequence (O.subsequence n))) (O.firstEndpointStateGraph_regimes full)
  have heq : (fun n j => (O.centralArgumentExpressions j).eval
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstEndpointStateGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) =
      (fun n => F.middleAnchor
        (T.originalPoint (B.subsequence (O.subsequence n)))) := by
    funext n
    exact (O.centralArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
      (O.centralComposedAnchor_original full (full.2.2.2.2.2 n))
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedBoundaryLargeAnchorArity a D.spec) =>
    Nonempty (TerminalCallSequenceRegime F.middleCall z)) heq) ⟨.large O.middleRoom⟩

def CentralFiniteGraph : Prop :=
  O.centralSourceGraph.base = O.firstFiniteSourceDomain ∧
  (∀ z ∈ O.centralSourceGraph.ambient,
    (∀ j, (O.centralSourceEquations j).RegularAt z ∧
      (O.centralSourceEquations j).eval z = O.centralSourceGraph.equation z j) ∧
    ∀ j, (O.centralSourceCalls j).arguments z ∈ (O.centralSourceCalls j).primitive.kernel.domain) ∧
  (∀ x ∈ O.fullDomain,
    terminalExtensionNewProjection a (MixedBoundaryFirstSourceExtra a D.spec+1) (MixedBoundaryLargeAnchorArity a D.spec)
      (Fin.append x (O.centralSourceGraph.branch x)) = F.middleAnchor x) ∧
  (∀ᶠ n in atTop, T.originalPoint (B.subsequence (O.subsequence n)) ∈ O.centralSourceGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.centralSourceCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.centralSourceCalls j)
    (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
      (O.centralSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))))

/-- Both actual sources have independent admissions on the same finite
ambient graph. The central anchor keeps the actual old and auxiliary
coordinates, library and room, together with the first source regime.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem central_finite_graph (full : O.FullComposition) : O.CentralFiniteGraph :=
  ⟨rfl,fun _ hz => ⟨O.centralSourceEquations_finite hz,O.centralSourceGraph_calls hz⟩,
    fun _ hx => (O.centralSourceGraph_anchor hx).trans (O.centralComposedAnchor_original full hx),
    O.firstFiniteSourceDomain_actual full,O.centralSourceGraph_sources,O.centralSourceGraph_regimes full⟩

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
