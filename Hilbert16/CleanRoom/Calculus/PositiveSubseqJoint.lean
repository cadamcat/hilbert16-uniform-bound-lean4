import Mathlib
/-! # One subsequence for finitely many properties, and one case along it

Properties of subsequences which pass to further subsequences, each of which every subsequence can be refined to, can
be had together along one subsequence when they are finitely many: refine for one after the other. And along every
sequence a property of the indices holds at every member of a subsequence or fails at every member of one. These read
finitely many leaves along one subsequence and split the points into two cases.
Source: `03-separation.tex:1128–1147,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter

/-- Finitely many properties of subsequences, each passing to further subsequences and each reached by refining every
subsequence, hold together along a refinement of every subsequence. -/
theorem exists_common_subseq {X : Type} (s : Finset X) (P : X → (ℕ → ℕ) → Prop)
    (mono : ∀ x φ ψ, StrictMono ψ → P x φ → P x (φ ∘ ψ))
    (h : ∀ x ∈ s, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P x (φ ∘ ψ)) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ x ∈ s, P x (φ ∘ ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun φ _ => ⟨id, strictMono_id, fun x hx => by simp at hx⟩
  | insert a s _ ih =>
    intro φ hφ
    obtain ⟨ψ₁, hψ₁, h₁⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx)) φ hφ
    obtain ⟨ψ₂, hψ₂, h₂⟩ := h a (Finset.mem_insert_self a s) (φ ∘ ψ₁) (hφ.comp hψ₁)
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₂
    · exact mono x (φ ∘ ψ₁) ψ₂ hψ₂ (h₁ x hx)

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

/-- Along a subsequence of a given one a property of the indices holds at every member or fails at every member. -/
theorem exists_subseq_cases_of (φ : ℕ → ℕ) (hφ : StrictMono φ) (P : ℕ → Prop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∀ q, P (φ (ψ q))) ∨ ∀ q, ¬ P (φ (ψ q))) :=
  exists_subseq_cases (fun q => P (φ q))

#print axioms exists_common_subseq
#print axioms exists_subseq_cases
#print axioms exists_subseq_cases_of

end Hilbert16.CleanRoom
