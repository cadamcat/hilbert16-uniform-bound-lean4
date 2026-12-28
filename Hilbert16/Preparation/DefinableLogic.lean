import Hilbert16.Preparation.Statements
/-!
# Logical closure of restricted analytic definability

The concrete definability generators are closed under finite Boolean
operations and existential or universal quantification over finite
coordinate blocks.
-/

universe u

namespace Hilbert16.Preparation

open Set

namespace GloballySubanalytic

/-- The whole coordinate space is definable. -/
theorem univ {n : ℕ} : GloballySubanalytic (Set.univ : Set (Space n)) := by
  simpa using (GloballySubanalytic.polynomial (n := n) (MvPolynomial.C (1 : ℝ)))

/-- The empty set is definable. -/
theorem empty {n : ℕ} : GloballySubanalytic (∅ : Set (Space n)) := by
  simpa using (GloballySubanalytic.univ (n := n)).compl

/-- Definability is closed under binary unions. -/
theorem union {n : ℕ} {S T : Set (Space n)}
    (hS : GloballySubanalytic S) (hT : GloballySubanalytic T) :
    GloballySubanalytic (S ∪ T) := by
  simpa only [compl_inter, compl_compl] using (hS.compl.inter hT.compl).compl

/-- A conjunction indexed by a finite set preserves definability. -/
theorem forall_finset {n : ℕ} {ι : Type u} (s : Finset ι)
    {p : ι → Space n → Prop}
    (h : ∀ i ∈ s, GloballySubanalytic {x | p i x}) :
    GloballySubanalytic {x | ∀ i ∈ s, p i x} := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa using (GloballySubanalytic.univ (n := n))
  | @insert i s hi ih =>
      intro h
      have hhead := h i (Finset.mem_insert_self i s)
      have htail := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      convert hhead.inter htail using 1
      ext x
      simp

/-- Definability is closed under intersections over a finite type. -/
theorem iInter {n : ℕ} {ι : Type u} [Fintype ι]
    {S : ι → Set (Space n)} (hS : ∀ i, GloballySubanalytic (S i)) :
    GloballySubanalytic (⋂ i, S i) := by
  classical
  convert forall_finset (Finset.univ : Finset ι)
    (p := fun i x => x ∈ S i) (fun i _ => hS i) using 1
  ext x
  simp

/-- Definability is closed under unions over a finite type. -/
theorem iUnion {n : ℕ} {ι : Type u} [Fintype ι]
    {S : ι → Set (Space n)} (hS : ∀ i, GloballySubanalytic (S i)) :
    GloballySubanalytic (⋃ i, S i) := by
  simpa using (GloballySubanalytic.iInter (fun i => (hS i).compl)).compl

/-- Existential quantification over a finite coordinate block preserves definability. -/
theorem exists_block {n m : ℕ} {T : Set (Space (n + m))}
    (hT : GloballySubanalytic T) :
    GloballySubanalytic {x : Space n | ∃ y : Space m, Fin.append x y ∈ T} := by
  induction m with
  | zero =>
      have happend (x : Space n) (y : Space 0) : Fin.append x y = x := by
        simpa using Fin.append_right_nil x y rfl
      have hset : {x : Space n | ∃ y : Space 0, Fin.append x y ∈ T} = T := by
        ext x
        constructor
        · rintro ⟨y, hy⟩
          rwa [happend] at hy
        · intro hx
          exact ⟨Fin.elim0, by simpa only [happend] using hx⟩
      rw [hset]
      exact hT
  | succ m ih =>
      have hset : {x : Space n | ∃ y : Space (m + 1), Fin.append x y ∈ T} =
          {x : Space n | ∃ y : Space m, ∃ t : ℝ, Fin.snoc (Fin.append x y) t ∈ T} := by
        ext x
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨Fin.init y, y (Fin.last m), ?_⟩
          simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hy
        · rintro ⟨y, t, hy⟩
          exact ⟨Fin.snoc y t, by simpa only [Fin.append_snoc] using hy⟩
      rw [hset]
      exact ih (GloballySubanalytic.projection hT)

/-- Universal quantification over a finite coordinate block preserves definability. -/
theorem forall_block {n m : ℕ} {T : Set (Space (n + m))}
    (hT : GloballySubanalytic T) :
    GloballySubanalytic {x : Space n | ∀ y : Space m, Fin.append x y ∈ T} := by
  convert hT.compl.exists_block.compl using 1
  ext x
  simp

end GloballySubanalytic

end Hilbert16.Preparation
