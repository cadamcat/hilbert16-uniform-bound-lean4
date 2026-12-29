import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCentralSourceGraph
/-! # The same central source library and independent room on the two-call graph -/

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

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
