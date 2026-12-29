import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceGraph
/-! # The same first-source library and room on the actual argument graph -/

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

theorem firstSourceExpressions_actual (full : O.FullComposition) (n : ℕ) :
    (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) =
      D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) true := by
  have hl := mixedUndampedLeftArguments_original C U
    (x := D.originalPoint (T.subsequence (O.subsequence n))) (D.selection.admitted _)
  exact (O.firstSourceArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
    ((congrArg (mixedIntegerSeriesArguments C (D.fieldRoom true) D.normalization T.cutData.cut
      (O.operation (true,true)).operation) hl).trans (full.1.2.1 n true).2.2.1)

theorem firstSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstSourceCalls j)
      (fun n => Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstSourceGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.firstSourceEntryGraph
    (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+a))) (D.source true).call
    O.firstSourceArgumentExpressions _ _
    (fun n => D.originalPoint (T.subsequence (O.subsequence n))) (fun j => j.elim0)
  have heq : (fun n j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (D.originalPoint (T.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (D.originalPoint (T.subsequence (O.subsequence n)))))) =
      (fun n => D.secondaryArguments T.cutData.cut (T.subsequence (O.subsequence n)) true) := by
    funext n
    exact O.firstSourceExpressions_actual full n
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedIntegerArity S) =>
    Nonempty (TerminalCallSequenceRegime (D.source true).call z)) heq) ⟨.large (O.room true)⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
