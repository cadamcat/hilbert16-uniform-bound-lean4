import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceGraph
/-! # The same central source library and independent room on the two-call graph -/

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

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
