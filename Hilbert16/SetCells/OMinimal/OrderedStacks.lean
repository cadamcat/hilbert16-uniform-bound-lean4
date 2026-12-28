import Hilbert16.Preparation.CylinderPartitions
import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.GraphPartitions
import Hilbert16.Preparation.Statements
/-!
# Ordered stacks of graphs and gaps

A finite strictly ordered family of definable analytic functions on an
analytic cell partitions the cylinder over that cell. Each piece is the
graph of one function or one open gap between consecutive functions, and
each piece projects onto the whole base.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

private theorem init_image_of_nonempty_fibers' {n : ℕ} {B : Set (Space n)}
    (T : Space n → Set ℝ) (hT : ∀ x ∈ B, (T x).Nonempty) :
    (fun z : Space (n + 1) => (Fin.init z : Space n)) ''
      {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) ∈ T (Fin.init z)} = B := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz.1
  · intro hx
    obtain ⟨t, ht⟩ := hT x hx
    refine ⟨(Fin.snoc x t : Space (n + 1)), ?_, ?_⟩
    · change Fin.init (Fin.snoc x t : Space (n + 1)) ∈ B ∧ _
      simpa only [Fin.init_snoc, Fin.snoc_last] using And.intro hx ht
    · simp only [Fin.init_snoc]

/-- Ordered analytic graphs and their complementary gaps partition their full
base cylinder, and every cell projects onto the whole base. -/
theorem exists_ordered_stack {n c : ℕ} {B : Set (Space n)}
    (hB : IsAnalyticCell B) (g : Fin c → Space n → ℝ)
    (hgdef : ∀ i, GloballySubanalyticOn B (g i))
    (hga : ∀ i, AnalyticOn ℝ (g i) B)
    (hmono : ∀ x ∈ B, StrictMono (fun i => g i x)) :
    ∃ D : AnalyticCellPartition {z : Space (n + 1) | Fin.init z ∈ B},
      D.count = 2 * c + 1 ∧
      (∀ k, (fun z : Space (n + 1) => (Fin.init z : Space n)) '' D.cell k = B) ∧
      (∀ k i, D.cell k ⊆ {z : Space (n + 1) |
        Fin.init z ∈ B ∧ z (Fin.last n) = g i (Fin.init z)} ∨
        Disjoint (D.cell k) {z : Space (n + 1) |
          Fin.init z ∈ B ∧ z (Fin.last n) = g i (Fin.init z)}) ∧
      ∀ k, (∃ i, D.cell k = {z : Space (n + 1) |
          Fin.init z ∈ B ∧ z (Fin.last n) = g i (Fin.init z)}) ∨
        ∃ j : Fin (c + 1), D.cell k = {z : Space (n + 1) |
          Fin.init z ∈ B ∧ InOrderedGap (fun i => g i (Fin.init z)) j (z (Fin.last n))} := by
  classical
  let G : Fin c → Set (Space (n + 1)) := fun i =>
    {z | Fin.init z ∈ B ∧ z (Fin.last n) = g i (Fin.init z)}
  let H : Fin (c + 1) → Set (Space (n + 1)) := fun j =>
    {z | Fin.init z ∈ B ∧ InOrderedGap (fun i => g i (Fin.init z)) j (z (Fin.last n))}
  have hG (i : Fin c) : IsAnalyticCell (G i) :=
    IsAnalyticCell.graph hB (g i) (hgdef i) (hga i)
  have hGinit (i : Fin c) :
      (fun z : Space (n + 1) => (Fin.init z : Space n)) '' G i = B :=
    init_image_of_nonempty_fibers' (fun x => {g i x}) (fun _ _ => singleton_nonempty _)
  have hH (j : Fin (c + 1)) : IsAnalyticCell (H j) ∧
      (fun z : Space (n + 1) => (Fin.init z : Space n)) '' H j = B := by
    by_cases hc : c = 0
    · subst c
      have heq : H j = {z : Space (n + 1) | Fin.init z ∈ B} := by
        ext z
        simp only [H, InOrderedGap, mem_ofPred_eq]
        simp
      rw [heq]
      refine ⟨IsAnalyticCell.cylinder hB, ?_⟩
      simpa only [mem_univ, and_true] using
        init_image_of_nonempty_fibers' (B := B) (fun _ => univ)
          (fun _ _ => ⟨0, mem_univ _⟩)
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    by_cases hj0 : j.val = 0
    · let i : Fin c := ⟨0, hcpos⟩
      have heq : H j = {z : Space (n + 1) |
          Fin.init z ∈ B ∧ z (Fin.last n) < g i (Fin.init z)} := by
        ext z
        constructor
        · rintro ⟨hz, ht⟩
          exact ⟨hz, ht.2 i (by dsimp [i]; omega)⟩
        · rintro ⟨hz, ht⟩
          refine ⟨hz, ?_, ?_⟩
          · intro k hk
            omega
          · intro k _
            have hik : i ≤ k := by change 0 ≤ k.val; exact Nat.zero_le _
            exact lt_of_lt_of_le ht ((hmono _ hz).monotone hik)
      rw [heq]
      exact ⟨IsAnalyticCell.lowerRegion hB (g i) (hgdef i) (hga i),
        init_image_of_nonempty_fibers' (fun x => Iio (g i x))
          (fun x _ => ⟨g i x - 1, by change g i x - 1 < g i x; linarith⟩)⟩
    by_cases hjc : j.val = c
    · let i : Fin c := ⟨c - 1, by omega⟩
      have heq : H j = {z : Space (n + 1) |
          Fin.init z ∈ B ∧ g i (Fin.init z) < z (Fin.last n)} := by
        ext z
        constructor
        · rintro ⟨hz, ht⟩
          exact ⟨hz, ht.1 i (by dsimp [i]; omega)⟩
        · rintro ⟨hz, ht⟩
          refine ⟨hz, ?_, ?_⟩
          · intro k _
            have hki : k ≤ i := by change k.val ≤ c - 1; omega
            exact lt_of_le_of_lt ((hmono _ hz).monotone hki) ht
          · intro k hk
            have hkc := k.isLt
            omega
      rw [heq]
      exact ⟨IsAnalyticCell.upperRegion hB (g i) (hgdef i) (hga i),
        init_image_of_nonempty_fibers' (fun x => Ioi (g i x))
          (fun x _ => ⟨g i x + 1, by change g i x < g i x + 1; linarith⟩)⟩
    have hjlt : j.val < c := by have hj := j.isLt; omega
    let lo : Fin c := ⟨j.val - 1, by omega⟩
    let hi : Fin c := ⟨j.val, hjlt⟩
    have hlohi : lo < hi := by change j.val - 1 < j.val; omega
    have heq : H j = {z : Space (n + 1) | Fin.init z ∈ B ∧
        g lo (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g hi (Fin.init z)} := by
      ext z
      constructor
      · rintro ⟨hz, ht⟩
        exact ⟨hz, ht.1 lo (by dsimp [lo]; omega), ht.2 hi le_rfl⟩
      · rintro ⟨hz, hlo, hhi⟩
        refine ⟨hz, ?_, ?_⟩
        · intro k hk
          have hklo : k ≤ lo := by change k.val ≤ j.val - 1; omega
          exact lt_of_le_of_lt ((hmono _ hz).monotone hklo) hlo
        · intro k hk
          have hhik : hi ≤ k := hk
          exact lt_of_lt_of_le hhi ((hmono _ hz).monotone hhik)
    rw [heq]
    exact ⟨IsAnalyticCell.band hB (g lo) (g hi) (hgdef lo) (hgdef hi)
        (hga lo) (hga hi) (fun x hx => hmono x hx hlohi),
      init_image_of_nonempty_fibers' (fun x => Ioo (g lo x) (g hi x))
        (fun x hx => exists_between (hmono x hx hlohi))⟩
  let C : Fin c ⊕ Fin (c + 1) → Set (Space (n + 1)) := Sum.elim G H
  have hC (i) : IsAnalyticCell (C i) := by
    cases i with
    | inl i => exact hG i
    | inr j => exact (hH j).1
  have hCinit (i) :
      (fun z : Space (n + 1) => (Fin.init z : Space n)) '' C i = B := by
    cases i with
    | inl i => exact hGinit i
    | inr j => exact (hH j).2
  have hcover (z : Space (n + 1)) : Fin.init z ∈ B ↔ ∃ i, z ∈ C i := by
    constructor
    · intro hz
      rcases exists_entry_or_orderedGap (hmono _ hz) (z (Fin.last n)) with heq | hgap
      · obtain ⟨i, hi⟩ := heq
        exact ⟨Sum.inl i, hz, hi⟩
      · obtain ⟨j, hj⟩ := hgap
        exact ⟨Sum.inr j, hz, hj⟩
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => exact hi.1
      | inr j => exact hi.1
  have hdisjoint (i j) (hij : i ≠ j) : Disjoint (C i) (C j) := by
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            exact hij (congrArg Sum.inl ((hmono _ hzi.1).injective (hzi.2.symm.trans hzj.2)))
        | inr j => exact hzj.2.ne_entry i hzi.2
    | inr i =>
        cases j with
        | inl j => exact hzi.2.ne_entry j hzj.2
        | inr j => exact hij (congrArg Sum.inr (hzi.2.index_eq hzj.2))
  let e : Fin c ⊕ Fin (c + 1) ≃ Fin (c + (c + 1)) := finSumFinEquiv
  let D : AnalyticCellPartition {z : Space (n + 1) | Fin.init z ∈ B} :=
    { count := c + (c + 1)
      cell := fun k => C (e.symm k)
      analyticCell := fun k => hC (e.symm k)
      definableCell := fun k => (hC (e.symm k)).globallySubanalytic
      cover := by
        intro z
        change (Fin.init z ∈ B) ↔ _
        rw [hcover]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨e i, by simpa only [Equiv.symm_apply_apply] using hi⟩
        · rintro ⟨k, hk⟩
          exact ⟨e.symm k, hk⟩
      disjoint := fun k l hkl => hdisjoint _ _ (fun h => hkl (e.symm.injective h))
      cylindrical := by
        intro m hm k l
        by_cases hmn : m ≤ n
        · left
          rw [initialCoordinates_image_of_init_image_eq (hCinit _) hmn hm,
            initialCoordinates_image_of_init_image_eq (hCinit _) hmn hm]
        · have heq : m = n + 1 := by omega
          subst m
          have hid : (initialCoordinates (n + 1) hm : Space (n + 1) → Space (n + 1)) = id := by
            funext z a
            rfl
          simp only [hid, Set.image_id]
          by_cases hkl : k = l
          · exact Or.inl (congrArg (fun k => C (e.symm k)) hkl)
          · exact Or.inr (hdisjoint _ _ (fun h => hkl (e.symm.injective h))) }
  refine ⟨D, by dsimp [D]; omega, (fun k => hCinit (e.symm k)), ?_, ?_⟩
  rotate_left
  · intro k
    change (∃ i, C (e.symm k) = G i) ∨ ∃ j, C (e.symm k) = H j
    cases e.symm k with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  intro k i
  change C (e.symm k) ⊆ G i ∨ Disjoint (C (e.symm k)) (G i)
  cases hek : e.symm k with
  | inl j =>
      by_cases hji : j = i
      · left
        subst j
        exact Subset.rfl
      · exact Or.inr (hdisjoint (Sum.inl j) (Sum.inl i) (fun h => hji (Sum.inl.inj h)))
  | inr j =>
      exact Or.inr (hdisjoint (Sum.inr j) (Sum.inl i) (by intro h; cases h))

end Hilbert16.SetCells.OMinimal
