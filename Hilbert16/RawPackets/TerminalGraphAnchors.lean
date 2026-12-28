import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Admission of the enlarged zero-sequence anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint

/-- The exact zero germ places every enlarged zero-sequence anchor in the
terminal domain. Each germ is chosen separately at its own anchor.
Source: 11-counting.tex:670–702,705–714. -/
theorem DivergentTerminalGraph.anchor_mem_domain_of_zero_sequence
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) (hzero : ∀ q, sequence q ∈ G.zeros)
    (q : ℕ) : terminalGraphSequence T q ∈ T.domain := by
  obtain ⟨U, _, hanchor, hgerm⟩ := T.zero_germ q
  exact ((hgerm _ hanchor).mpr
    ⟨sequence (T.subsequence q), ⟨hzero _, T.admissible q⟩, rfl⟩).1

end Hilbert16.RawPackets
