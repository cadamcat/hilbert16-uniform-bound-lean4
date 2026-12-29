import Mathlib
/-! # One subsequence for finitely many properties, and one case along it

Properties of subsequences which pass to further subsequences, each of which every subsequence can be refined to, can
be had together along one subsequence when they are finitely many: refine for one after the other. And along every
sequence a property of the indices holds at every member of a subsequence or fails at every member of one. These read
finitely many leaves along one subsequence and split the points into two cases.
Source: `03-separation.tex:1128–1147,1335–1374`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter

/-- Along every sequence a property of the indices holds at every member of a subsequence or fails at every member of
one. -/
theorem exists_subseq_cases (P : ℕ → Prop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∀ q, P (ψ q)) ∨ ∀ q, ¬ P (ψ q)) := by
  by_cases hP : ∃ᶠ q in atTop, P q
  · obtain ⟨ψ, hψ, hP'⟩ := Filter.extraction_of_frequently_atTop hP
    exact ⟨ψ, hψ, Or.inl hP'⟩
  · have hP' : ∃ᶠ q in atTop, ¬ P q := by
      rw [Filter.not_frequently] at hP
      exact hP.frequently
    obtain ⟨ψ, hψ, hnP⟩ := Filter.extraction_of_frequently_atTop hP'
    exact ⟨ψ, hψ, Or.inr hnP⟩

end Hilbert16.CleanRoom
