import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalRatioSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RatioLimitSelection
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Joint primary-clock limits of original terminal calls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A selected finite nonnegative or positive-infinite clock limit survives
every further strict subsequence. Source: 11-counting.tex:724–750,838–854. -/
theorem nonnegative_clock_limit_reindex {f : ℕ → ℝ}
    (limit : (∃ r : ℝ, 0 ≤ r ∧ Tendsto f atTop (𝓝 r)) ∨ Tendsto f atTop atTop)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    (∃ r : ℝ, 0 ≤ r ∧ Tendsto (f ∘ σ) atTop (𝓝 r)) ∨
      Tendsto (f ∘ σ) atTop atTop := by
  rcases limit with ⟨r, hr, hlimit⟩ | hlarge
  · exact Or.inl ⟨r, hr, hlimit.comp hσ.tendsto_atTop⟩
  · exact Or.inr (hlarge.comp hσ.tendsto_atTop)

/-- Both primary clocks of every used admitted call have finite nonnegative
or positive-infinite limits on one common strict subsequence. Unused calls
require no admission. The actual calls and their independent arguments are
unchanged. Source: 11-counting.tex:724–750,838–854. -/
theorem terminal_calls_primary_clock_limits {D count : ℕ}
    (P : Fin count → PrimitiveCall D) (used : Finset (Fin count)) (z : ℕ → Space D)
    (admitted : ∀ j ∈ used, ∀ q, (P j).arguments (z q) ∈ (P j).primitive.kernel.domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ used, ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
          (fun q => (P j).primitive.model.clock i ((P j).arguments (z (σ q)))) atTop (𝓝 r)) ∨
        Tendsto (fun q => (P j).primitive.model.clock i
          ((P j).arguments (z (σ q)))) atTop atTop) := by
  classical
  let f (i : Fin 2) (j : Fin count) (q : ℕ) : ℝ := if j ∈ used then
    (P j).primitive.model.clock i ((P j).arguments (z q)) else 0
  have hnonnegative (i : Fin 2) (j : Fin count) (q : ℕ) : 0 ≤ f i j q := by
    dsimp only [f]
    split_ifs with hj
    · have hb := primitive_admitted_clock_bounds (P j).primitive.model _ (admitted j hj q)
      fin_cases i
      · exact hb.1.le
      · exact hb.2
    · exact le_rfl
  have hboth (j : Fin (count + count)) (q : ℕ) :
      0 ≤ Fin.append (f 0) (f 1) j q := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [Fin.append_left] using hnonnegative 0 k q
    · simpa only [Fin.append_right] using hnonnegative 1 k q
  obtain ⟨σ, hσ, hlimit⟩ := nonnegative_ratios_common_limits
    (Fin.append (f 0) (f 1)) hboth
  refine ⟨σ, hσ, fun j hj i => ?_⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simpa only [Fin.append_left, f, if_pos hj, Function.comp_def] using
      hlimit (j.castAdd count)
  · simpa only [Fin.append_right, f, if_pos hj, Function.comp_def] using
      hlimit (j.natAdd count)

/-- The original total-zero sequence produces the joint limits of all
used primary clocks, with no clock-limit service supplied by the caller.
Source: 11-counting.tex:704–750,838–854. -/
theorem terminal_original_call_primary_clock_limits
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ E.usedCalls, ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
          (fun q => (E.call j).primitive.model.clock i
            ((E.call j).arguments (S.original extra (sequence (σ q))))) atTop (𝓝 r)) ∨
        Tendsto (fun q => (E.call j).primitive.model.clock i
          ((E.call j).arguments (S.original extra (sequence (σ q))))) atTop atTop) :=
  terminal_calls_primary_clock_limits E.call E.usedCalls (fun q => S.original extra (sequence q))
    (fun j hj => Hilbert16.TerminalRecords.kernelArgumentRegular_proof E G sequence hzero j hj)

end Hilbert16.RawPackets
