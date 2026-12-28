import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockCompactness
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # One joint ordinary-argument limit for the original terminal calls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- All used original calls select their ordinary arguments together.
Unused calls are filled by zero and impose no admission requirement.
The common choice precedes every subsequent source, cut and graph.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem terminal_calls_nonclock_limits {D count : ℕ}
    (P : Fin count → PrimitiveCall D) (used : Finset (Fin count)) (z : ℕ → Space D)
    (admitted : ∀ j ∈ used, ∀ q, (P j).arguments (z q) ∈ (P j).primitive.kernel.domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ limit : ∀ j, Space (P j).argumentCount, ∀ j ∈ used,
        Tendsto (fun q => (P j).primitive.model.withoutClocks
          ((P j).arguments (z (σ q)))) atTop (𝓝 (limit j)) := by
  classical
  choose B hcompact hinside using fun j => primitive_withoutClocks_compact (P j).primitive.model
  let box : Set (∀ j, Space (P j).argumentCount) :=
    Set.pi Set.univ (fun j => if j ∈ used then B j else {0})
  have hc : IsCompact box := isCompact_univ_pi fun j => by
    split_ifs
    · exact hcompact j
    · exact isCompact_singleton
  let tuple (q : ℕ) (j : Fin count) : Space (P j).argumentCount :=
    if j ∈ used then (P j).primitive.model.withoutClocks ((P j).arguments (z q)) else 0
  have hi (q : ℕ) : tuple q ∈ box := by
    intro j _
    dsimp only [tuple]
    split_ifs with hj
    · exact hinside j _ (admitted j hj q)
    · exact rfl
  obtain ⟨limit, _, σ, hσ, hlimit⟩ := hc.tendsto_subseq hi
  refine ⟨σ, hσ, limit, fun j hj => ?_⟩
  simpa only [tuple, Function.comp_def, if_pos hj] using tendsto_pi_nhds.mp hlimit j

/-- The original zero sequence supplies every used-call admission for
the joint ordinary limit. No limiting tuple or source is supplied by the
terminal caller. Source: 11-counting.tex:704–778,838–871. -/
theorem terminal_original_call_nonclock_limits
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ limit : ∀ j, Space (E.call j).argumentCount, ∀ j ∈ E.usedCalls,
        Tendsto (fun q => (E.call j).primitive.model.withoutClocks
          ((E.call j).arguments (S.original extra (sequence (σ q))))) atTop (𝓝 (limit j)) :=
  terminal_calls_nonclock_limits E.call E.usedCalls (fun q => S.original extra (sequence q))
    (fun j hj => Hilbert16.TerminalRecords.kernelArgumentRegular_proof E G sequence hzero j hj)

end Hilbert16.RawPackets
