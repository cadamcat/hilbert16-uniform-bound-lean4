import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
/-! # The actual first endpoint state keeps its source library and independent room -/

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

theorem firstEndpointStateGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstEndpointStateCalls j)
      (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstEndpointStateGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := by
  intro j
  obtain ⟨room⟩ := O.firstSourceGraph_regimes full j
  exact ⟨terminalExtendedCallRegime 1 (O.firstSourceCalls j) _ _
    (fun n => O.firstEndpointStateGraph_old _) room⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
