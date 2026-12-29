import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceGraph
/-! # The same first-source library and room on the actual argument graph -/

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

theorem firstSourceExpressions_actual (full : O.FullComposition) (n : ℕ) :
    (fun j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) =
      T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) true := by
  have hl := F.leftArguments_original
    (x := T.originalPoint (B.subsequence (O.subsequence n))) (T.selection.admitted _)
  exact (O.firstSourceArgumentExpressions_eval (full.2.2.2.2.2 n)).trans
    ((congrArg (mixedIntegerSeriesArguments D.referenceCertificate (T.fieldRoom true) T.normalization B.cutData.cut
      (O.operation (true,true)).operation) hl).trans (full.1.2.1 n true).2.2.1)

theorem firstSourceGraph_regimes (full : O.FullComposition) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (O.firstSourceCalls j)
      (fun n => Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstSourceGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) := by
  apply terminalSourceArgumentGraph_regimes O.firstSourceEntryGraph
    (Fin.elim0 : Fin 0 → PrimitiveCall (a+(2+MixedOriginalArity D.spec))) (T.source true).call
    O.firstSourceArgumentExpressions _ _
    (fun n => T.originalPoint (B.subsequence (O.subsequence n))) (fun j => j.elim0)
  have heq : (fun n j => (O.firstSourceArgumentExpressions j).eval
      (Fin.append (T.originalPoint (B.subsequence (O.subsequence n)))
        (O.firstSourceEntryGraph.branch (T.originalPoint (B.subsequence (O.subsequence n)))))) =
      (fun n => T.secondaryArguments B.cutData.cut (B.subsequence (O.subsequence n)) true) := by
    funext n
    exact O.firstSourceExpressions_actual full n
  exact Eq.mpr (congrArg (fun z : ℕ → Space (MixedIntegerArity D.spec) =>
    Nonempty (TerminalCallSequenceRegime (T.source true).call z)) heq) ⟨.large (O.room true)⟩

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
