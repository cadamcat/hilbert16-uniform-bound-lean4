import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.GraphPartitions
/-!
# Cylindrical partitions by graphs and gaps

A finite strictly ordered family of definable analytic functions partitions
its base cylinder into graph cells and the intervening open regions.
-/

namespace Hilbert16.Preparation

open Set

/-- The open gap with exactly the first `j` entries of an ordered tuple below it. -/
def InOrderedGap {c : ℕ} (v : Fin c → ℝ) (j : Fin (c + 1)) (t : ℝ) : Prop :=
  (∀ i, i.val < j.val → v i < t) ∧ (∀ i, j.val ≤ i.val → t < v i)

/-- A point of an open gap is different from every entry of the tuple. -/
theorem InOrderedGap.ne_entry {c : ℕ} {v : Fin c → ℝ}
    {j : Fin (c + 1)} {t : ℝ} (h : InOrderedGap v j t) (i : Fin c) : t ≠ v i := by
  by_cases hij : i.val < j.val
  · exact (h.1 i hij).ne'
  · exact (h.2 i (Nat.le_of_not_gt hij)).ne

/-- Two open gaps containing the same scalar have the same index. -/
theorem InOrderedGap.index_eq {c : ℕ} {v : Fin c → ℝ}
    {j k : Fin (c + 1)} {t : ℝ}
    (hj : InOrderedGap v j t) (hk : InOrderedGap v k t) : j = k := by
  have hle {a b : Fin (c + 1)} (ha : InOrderedGap v a t)
      (hb : InOrderedGap v b t) : a ≤ b := by
    by_contra h
    have hba : b.val < a.val := Fin.lt_def.mp (lt_of_not_ge h)
    let i : Fin c := ⟨b.val, by omega⟩
    exact (lt_asymm (ha.1 i hba) (hb.2 i le_rfl))
  exact le_antisymm (hle hj hk) (hle hk hj)

/-- Every scalar is an entry of a strictly increasing tuple or lies in one of its open gaps. -/
theorem exists_entry_or_orderedGap {c : ℕ} {v : Fin c → ℝ}
    (hv : StrictMono v) (t : ℝ) :
    (∃ i, t = v i) ∨ ∃ j : Fin (c + 1), InOrderedGap v j t := by
  classical
  by_cases heq : ∃ i, t = v i
  · exact Or.inl heq
  right
  have hne (i : Fin c) : t ≠ v i := fun hi => heq ⟨i, hi⟩
  let s : Finset (Fin c) := Finset.univ.filter (fun i => v i < t)
  by_cases hs : s.Nonempty
  · let i := s.max' hs
    have hi : v i < t := (Finset.mem_filter.mp (s.max'_mem hs)).2
    refine ⟨⟨i.val + 1, by omega⟩, ?_, ?_⟩
    · intro k hk
      change k.val < i.val + 1 at hk
      have hki : k ≤ i := by change k.val ≤ i.val; omega
      exact lt_of_le_of_lt (hv.monotone hki) hi
    · intro k hk
      change i.val + 1 ≤ k.val at hk
      have hnot : ¬v k < t := by
        intro hkt
        have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩
        have hki : k ≤ i := s.le_max' k hmem
        change k.val ≤ i.val at hki
        omega
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hne k)
  · refine ⟨0, ?_, ?_⟩
    · intro i hi
      exact False.elim (Nat.not_lt_zero _ hi)
    · intro i _
      have hnot : ¬v i < t := by
        intro hit
        exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hne i)

end Hilbert16.Preparation
