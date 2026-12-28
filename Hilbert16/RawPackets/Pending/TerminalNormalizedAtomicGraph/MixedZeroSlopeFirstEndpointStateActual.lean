import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointValueGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The actual first endpoint state keeps its source library and independent room -/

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

theorem firstEndpointStateGraph_sources :
    ∀ j, PrimitiveLibraryChartCohortSources (O.firstEndpointStateCalls j).primitive.library :=
  O.firstSourceGraph_sources

theorem firstEndpointStateGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstEndpointStateCalls j)
      (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstEndpointStateGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := by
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
    O.fullFirstValue x ∧ terminalExtensionNewProjection a (MixedFirstSourceExtra a S) 1
      (Fin.append x (O.firstEndpointStateGraph.branch x)) 0 = O.fullFirstValue x) ∧
  (∀ n,
    let x := D.originalPoint (T.subsequence (O.subsequence n))
    terminalExtensionNewProjection a (MixedFirstSourceExtra a S) 1
      (Fin.append x (O.firstEndpointStateGraph.branch x)) 0 =
      K.solution x (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1)) ∧
  (∀ᶠ n in atTop, D.originalPoint (T.subsequence (O.subsequence n)) ∈ O.firstEndpointStateGraph.base) ∧
  (∀ j, PrimitiveLibraryChartCohortSources (O.firstEndpointStateCalls j).primitive.library) ∧
  ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstEndpointStateCalls j)
    (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
      (O.firstEndpointStateGraph.branch (D.originalPoint (T.subsequence (O.subsequence n))))))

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

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
