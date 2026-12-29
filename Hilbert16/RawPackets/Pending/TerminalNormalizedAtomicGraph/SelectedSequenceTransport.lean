import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
/-! # Retaining terminal graphs after preliminary subsequence selection -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A bounded corner of a preliminary subsequence is a bounded corner of
the original sequence with the same graph rewritings and extensions.
Source: 11-counting.tex:724–836. -/
def boundedTerminalCornerFromSubsequence {a n m extra : ℕ} {S : OpenSystem a n m}
    {E : TerminalSystem S} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (C : BoundedTerminalJetCorner E G (sequence ∘ σ)) :
    BoundedTerminalJetCorner E G sequence where
  subsequence := σ ∘ C.subsequence
  strictMono := hσ.comp C.strictMono
  originalLimit := C.originalLimit
  original_converges := C.original_converges
  domain := C.domain
  rewriting := C.rewriting
  admitted := C.admitted
  bounded := C.bounded

end Hilbert16.RawPackets
