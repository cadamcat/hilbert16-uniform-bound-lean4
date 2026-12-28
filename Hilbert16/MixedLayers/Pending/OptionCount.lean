import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.Basic
/-!
# Counting entries of words of optional labels
-/

noncomputable section

namespace Hilbert16.MixedLayers

open scoped BigOperators

private theorem sum_beq_eq_one {r : ℕ} (c₀ : Fin r) :
    (∑ c : Fin r, (if (c₀ == c) then 1 else 0)) = 1 := by
  have hmem : c₀ ∈ Finset.univ := Finset.mem_univ c₀
  rw [Finset.sum_eq_single_of_mem c₀ hmem]
  · simp
  · intro b _ hne
    simp [beq_false_of_ne hne.symm]

/- Proof sketch. Induction on `L`. For `none :: L` only `count none` grows. For
`some c₀ :: L`, `List.count_cons` adds one exactly at `c = c₀`, so the sum over `c`
grows by one (`Finset.sum_add_distrib`, `Finset.sum_ite_eq'`). -/
/-- A word of optional labels has as many entries as its `none` entries plus
its `some c` entries summed over all labels. -/
theorem list_length_eq_count_none_add_sum {r : ℕ} (L : List (Option (Fin r))) :
    L.length = L.count none + ∑ c : Fin r, L.count (some c) := by
  induction L with
  | nil =>
    simp
  | cons x L ih =>
    cases x with
    | none =>
      simp only [List.length_cons]
      have hnone : (none :: L).count none = L.count none + 1 := by simp
      have hsome (c : Fin r) : (none :: L).count (some c) = L.count (some c) := by simp
      simp_rw [hnone, hsome]
      omega
    | some c₀ =>
      have hcount (c : Fin r) :
          (some c₀ :: L).count (some c) = L.count (some c) + if (c₀ == c) then 1 else 0 := by
        rw [List.count_cons]
        rfl
      simp only [List.length_cons]
      have hnone : (some c₀ :: L).count none = L.count none := by
        simp
      rw [hnone]
      have hsum :
          (∑ c : Fin r, (some c₀ :: L).count (some c)) =
            (∑ c : Fin r, L.count (some c)) + 1 := by
        simp_rw [hcount]
        rw [Finset.sum_add_distrib, sum_beq_eq_one]
      rw [hsum]
      omega

end Hilbert16.MixedLayers
