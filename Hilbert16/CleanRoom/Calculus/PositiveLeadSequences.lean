import Hilbert16.CleanRoom.Calculus.PositiveSequential
/-! # Uniform bounds from sequences with a growing lead

A bound monotone in its constant which holds, with some constant, eventually along every sequence of admitted points
ready at the levels `q` and with leads at least `q` holds with one constant at every admitted point ready at one level
with lead at least that level: otherwise a violating point at every level, with lead at least the level, gives such a
sequence. The lead of a point of a member is its distance from the cut of the member, so the sequences have points
receding from the cuts. Source: `03-separation.tex:91–101,1335–1354`; `04-calculus.tex:540–558`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- A bound monotone in its constant along every sequence of admitted points ready at the levels `q` with leads at
least `L` holds with one constant and one level at every admitted point with lead at least `L`. -/
theorem uniform_of_fixed_lead_sequences {ι : Type} (path : ι → FreePath F)
    (lead : ι → ℂ → ℝ) (admitted : ι → ℂ → Prop) (good : ℝ → ι → ℂ → Prop)
    (mono : ∀ K K' i z, K ≤ K' → good K i z → good K' i z) (L : ℝ)
    (sequences : ∀ (i : ℕ → ι) (z : ℕ → ℂ), (∀ q, admitted (i q) (z q)) →
      (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (path (i q)) (z q).re) → (∀ q : ℕ, L ≤ lead (i q) (z q)) →
      ∃ K : ℝ, ∀ᶠ q in atTop, good K (i q) (z q)) :
    ∃ (K : ℝ) (q₀ : ℕ), ∀ i z, admitted i z → (rateGapLevelThreshold m q₀).Ready (path i) z.re → L ≤ lead i z →
      good K i z := by
  by_contra none
  push Not at none
  choose i z hadm hready hlead hbad using fun q : ℕ => none q q
  obtain ⟨K, eventually⟩ := sequences i z hadm hready hlead
  obtain ⟨q, hq, hgood⟩ := (eventually.and (eventually_ge_atTop ⌈K⌉₊)).exists
  exact hbad q (mono K q (i q) (z q) ((Nat.le_ceil K).trans (by exact_mod_cast hgood)) hq)

end Hilbert16.CleanRoom
