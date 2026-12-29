import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
/-! # The actual first endpoint state keeps its source library and independent room -/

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

theorem firstEndpointStateGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstEndpointStateCalls j)
      (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstEndpointStateGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) := by
  intro j
  obtain ⟨room⟩ := O.firstSourceGraph_regimes full j
  exact ⟨terminalExtendedCallRegime 1 (O.firstSourceCalls j) _ _
    (fun n => O.firstEndpointStateGraph_old _) room⟩

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
