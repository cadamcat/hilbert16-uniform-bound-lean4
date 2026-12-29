import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastSourceGraph
/-! # The same three source libraries and independent rooms on the final graph -/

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

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
