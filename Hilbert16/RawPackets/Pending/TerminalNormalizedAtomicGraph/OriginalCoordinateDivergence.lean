import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Directions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalTerminalCorner
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SelectedSequenceTransport
/-! # Divergent original coordinates after exclusion of bounded terminal corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- If the original sequence has no bounded terminal corner, an actual
original coordinate diverges in absolute value on a strict subsequence.
The alternative finite tuple constructs the excluded corner internally.
Source: 11-counting.tex:772–789,838–854; 10-terminal.tex:973–1029. -/
theorem terminal_original_divergent_coordinate
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ coordinate : Fin (a + n + extra),
      Tendsto (fun q => |sequence (σ q) coordinate|) atTop atTop := by
  classical
  rcases Hilbert16.FlagSequences.convergent_or_direction sequence with
    ⟨v, σ, hσ, hlimit⟩ | ⟨v, σ, hσ, hv, hlarge, hlimit⟩
  · obtain ⟨C⟩ := terminal_bounded_corner_of_original_convergence E G (sequence ∘ σ)
      (fun q => hzero (σ q)) v hlimit
    exact False.elim (hcorner ⟨boundedTerminalCornerFromSubsequence σ hσ C⟩)
  · have hnonzero : v ≠ 0 := by
      intro hz
      simpa [hz] using hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hall
      exact hnonzero (funext hall)
    have hcoord := (tendsto_pi_nhds.mp hlimit) i
    have habs : Tendsto (fun q => |‖sequence (σ q)‖⁻¹ * sequence (σ q) i|)
        atTop (𝓝 |v i|) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hcoord.abs
    refine ⟨σ, hσ, i, ?_⟩
    apply (hlarge.atTop_mul_pos (abs_pos.mpr hi) habs).congr'
    filter_upwards [hlarge.eventually_gt_atTop 0] with q hq
    rw [abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _), ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hq), one_mul]

end Hilbert16.RawPackets
