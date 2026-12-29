import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastSourceGraph
/-! # The same three source libraries and independent rooms on the final graph -/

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

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
