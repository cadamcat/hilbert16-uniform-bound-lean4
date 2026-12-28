import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The actual first endpoint state keeps its source library and independent room -/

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

theorem firstEndpointStateGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.firstEndpointStateCalls j).primitive.library :=
  O.firstSourceGraph_sources

theorem firstEndpointStateGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstEndpointStateCalls j)
      (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstEndpointStateGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) := by
  intro j
  obtain ⟨room⟩ := O.firstSourceGraph_regimes full j
  exact ⟨terminalExtendedCallRegime 1 (O.firstSourceCalls j) _ _
    (fun n => O.firstEndpointStateGraph_old _) room⟩

def FirstEndpointFiniteState : Prop :=
  O.firstEndpointStateGraph.base = O.firstFiniteSourceDomain ∧
  (∀ z ∈ O.firstEndpointStateGraph.ambient,
    (∀ j, (O.firstEndpointStateEquations j).RegularAt z ∧
      (O.firstEndpointStateEquations j).eval z = O.firstEndpointStateGraph.equation z j) ∧
    ∀ j, (O.firstEndpointStateCalls j).arguments z ∈ (O.firstEndpointStateCalls j).primitive.kernel.domain) ∧
  (∀ z ∈ O.firstEndpointValueGraph.ambient, O.firstEndpointValueExpression.RegularAt z) ∧
  (∀ x ∈ O.fullDomain, O.firstEndpointValueExpression.eval (Fin.append x (O.firstSourceGraph.branch x)) =
    O.fullFirstValue x ∧ terminalExtensionNewProjection a (MixedBoundaryFirstSourceExtra a D.spec) 1
      (Fin.append x (O.firstEndpointStateGraph.branch x)) 0 = O.fullFirstValue x) ∧
  (∀ n,
    let x := T.originalPoint (B.subsequence (O.subsequence n))
    terminalExtensionNewProjection a (MixedBoundaryFirstSourceExtra a D.spec) 1
      (Fin.append x (O.firstEndpointStateGraph.branch x)) 0 =
      K.solution x (F.shift x)) ∧
  (∀ᶠ n in atTop, T.originalPoint (B.subsequence (O.subsequence n)) ∈ O.firstEndpointStateGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.firstEndpointStateCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstEndpointStateCalls j)
    (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
      (O.firstEndpointStateGraph.branch (T.originalPoint (B.subsequence (O.subsequence n))))))

/-- The original endpoint output supplies the next independent incoming
state. Its finite equation, full ambient source admission, actual value,
canonical library and independent call regime all survive together.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem first_endpoint_finite_state (full : O.FullComposition) : O.FirstEndpointFiniteState := by
  refine ⟨rfl,fun _ hz => ⟨O.firstEndpointStateEquations_finite hz,O.firstEndpointStateGraph_calls hz⟩,
    fun _ hz => hz.2,fun _ hx => ⟨O.firstEndpointValueExpression_eval hx,O.firstEndpointStateGraph_value hx⟩,
    ?_,O.firstFiniteSourceDomain_actual full,O.firstEndpointStateGraph_sources,O.firstEndpointStateGraph_regimes full⟩
  intro n
  have hx := full.2.2.2.2.2 n
  exact (O.firstEndpointStateGraph_value hx).trans (full.2.2.2.1 _ hx).1

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
