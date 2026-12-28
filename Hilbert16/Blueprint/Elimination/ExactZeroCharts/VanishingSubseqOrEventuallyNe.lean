import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.VanishingSubseq
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.VanishingSubseqStrict
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.VanishingSubseqZero
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `vanishing_subseq_or_eventually_ne`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

/-- A real sequence either vanishes along a strictly monotone subsequence or is
eventually nonzero. -/
theorem vanishing_subseq_or_eventually_ne (s : ℕ → ℝ) :
    (∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ q, s (sub q) = 0) ∨
      (∀ᶠ q in atTop, s q ≠ 0) := by
  by_cases h : ∃ N, ∀ q ≥ N, s q ≠ 0
  · right
    obtain ⟨N, hN⟩ := h
    exact Filter.eventually_atTop.mpr ⟨N, fun q hq => hN q hq⟩
  · left
    have hex : ∀ N, ∃ q, N ≤ q ∧ s q = 0 := by
      intro N
      by_contra hc
      exact h ⟨N, fun q hq hsq => hc ⟨q, hq, hsq⟩⟩
    choose f hf using hex
    exact ⟨vanishingSubseq f, vanishingSubseq_strict (fun N => (hf N).1),
      vanishingSubseq_zero (fun N => (hf N).2)⟩
