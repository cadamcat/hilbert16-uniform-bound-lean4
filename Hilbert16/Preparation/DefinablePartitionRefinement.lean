import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Disjoint
import Hilbert16.Preparation.Statements
/-!
# Combining finite definable partition refinements

Finite disjoint covers of the members of a finite disjoint cover combine
into one finite definable cover. An explicit equivalence with the dependent
leaf index set also transports data attached to the refined pieces.
-/

universe u

namespace Hilbert16.Preparation

/-- Dependent finite child partitions combine into one disjoint definable cover. -/
theorem exists_definable_partition_refinement {n : ℕ} {ι : Type u} [Fintype ι]
    (D : Set (Space n)) (E : ι → Set (Space n)) (c : ι → ℕ)
    (F : (i : ι) → Fin (c i) → Set (Space n))
    (hEcover : ∀ x, x ∈ D ↔ ∃ i, x ∈ E i)
    (hEdisjoint : ∀ i k, i ≠ k → Disjoint (E i) (E k))
    (hFdef : ∀ i j, GloballySubanalytic (F i j))
    (hFcover : ∀ i x, x ∈ E i ↔ ∃ j, x ∈ F i j)
    (hFdisjoint : ∀ i j k, j ≠ k → Disjoint (F i j) (F i k)) :
    ∃ (N : ℕ) (e : Fin N ≃ (Σ i : ι, Fin (c i))),
      (∀ j, GloballySubanalytic (F (e j).1 (e j).2)) ∧
      (∀ x, x ∈ D ↔ ∃ j, x ∈ F (e j).1 (e j).2) ∧
      ∀ j k, j ≠ k → Disjoint (F (e j).1 (e j).2) (F (e k).1 (e k).2) := by
  classical
  have hsubset (i : ι) (j : Fin (c i)) : F i j ⊆ E i :=
    fun x hx => (hFcover i x).mpr ⟨j, hx⟩
  have hleafdisjoint (p q : Σ i : ι, Fin (c i)) (hpq : p ≠ q) :
      Disjoint (F p.1 p.2) (F q.1 q.2) := by
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    by_cases hik : i = k
    · subst k
      apply hFdisjoint i j l
      intro h
      subst l
      exact hpq rfl
    · exact Disjoint.mono (hsubset i j) (hsubset k l) (hEdisjoint i k hik)
  let e : Fin (Fintype.card (Σ i : ι, Fin (c i))) ≃ (Σ i : ι, Fin (c i)) :=
    (Fintype.equivFin _).symm
  refine ⟨Fintype.card (Σ i : ι, Fin (c i)), e,
    (fun j => hFdef (e j).1 (e j).2), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := (hEcover x).mp hx
      obtain ⟨j, hxj⟩ := (hFcover i x).mp hxi
      refine ⟨e.symm ⟨i, j⟩, ?_⟩
      exact Eq.mpr (congrArg (fun p : Σ i : ι, Fin (c i) => x ∈ F p.1 p.2)
        (e.apply_symm_apply ⟨i, j⟩)) hxj
    · rintro ⟨j, hxj⟩
      exact (hEcover x).mpr ⟨(e j).1, hsubset (e j).1 (e j).2 hxj⟩
  · intro j k hjk
    exact hleafdisjoint (e j) (e k) (fun h => hjk (e.injective h))

end Hilbert16.Preparation
