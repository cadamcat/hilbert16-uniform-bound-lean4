import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.DirectChainNumeric
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
/-! # The finite loss along a normalized residual chain -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.FlagSequences

/-- A normalized derivative chain uses at most one scale factor per
fresh node. If the participating scales are bounded by M, the finite
chain costs at most the corresponding fixed power of M.
Source: `05-elimination.tex:120–155`. -/
theorem prepared_fresh_partial_upper {m k : ℕ} {F : FlagSignature m k} {S : Set (Fin m)}
    {last : Option (Fin k)} (graph : ResidualGraph F S last) {z d g : Space m} {M : ℝ} (hM : 1 ≤ M)
    (scale : ∀ i ∉ S, 0 ≤ z i ∧ z i ≤ M) (old : ∀ i ∈ S, d i = 0)
    (free : ∀ j, F.freeNode j ∉ S → |d (F.freeNode j)| ≤ 1)
    (rows : ∀ i, i ∉ range F.freeNode →
      d i = z i * ((∑ j, F.coefficient i j * d j) + g i))
    (terminal : ∀ i, i ∉ S → i ∉ range F.freeNode → (∀ j, j ∉ S → j ≤ i) → |g i| ≤ 1)
    (zero : ∀ i, i ∉ S → i ∉ range F.freeNode → (∃ j, j ∉ S ∧ i < j) → g i = 0) :
    ∀ i, i ∉ S → |d i| ≤ M ^ m := by
  classical
  suffices all : ∀ N : ℕ, ∀ i : Fin m, m ≤ i.val + N → i ∉ S → |d i| ≤ M ^ N from
    fun i hi => all m i (by omega) hi
  intro N
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi fresh
    by_cases independent : i ∈ range F.freeNode
    · obtain ⟨j, rfl⟩ := independent
      exact (free j fresh).trans (one_le_pow₀ hM)
    by_cases later : ∃ j, j ∉ S ∧ i < j
    · obtain ⟨j, next⟩ := nextAdded.exists fresh later
      have sum : (∑ l, F.coefficient i l * d l) = F.coefficient i j * d j := by
        apply Finset.sum_eq_single j
        · intro l _ ne
          by_cases kept : l ∈ S
          · rw [old l kept, mul_zero]
          · have no : ¬ nextAdded S i l := fun e => ne (e.unique next)
            rw [(graph.2.2 i l independent kept).2 no, zero_mul]
        · simp
      rw [rows i independent, sum, zero i fresh independent later, add_zero, abs_mul,
        abs_mul, (graph.2.2 i j independent next.2.1).1 next, one_mul, abs_of_nonneg (scale i fresh).1]
      have laterBound : |d j| ≤ M ^ N := ih j (by have := next.2.2.1; omega) next.2.1
      rw [pow_succ, mul_comm (M ^ N)]
      exact mul_le_mul (scale i fresh).2 laterBound (abs_nonneg _) ((zero_le_one : (0 : ℝ) ≤ 1).trans hM)
    · have max : ∀ j, j ∉ S → j ≤ i := fun j hj => le_of_not_gt fun h => later ⟨j, hj, h⟩
      have sum : (∑ l, F.coefficient i l * d l) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        by_cases kept : l ∈ S
        · rw [old l kept, mul_zero]
        · have no : ¬ nextAdded S i l := fun e => later ⟨l, kept, e.2.2.1⟩
          rw [(graph.2.2 i l independent kept).2 no, zero_mul]
      rw [rows i independent, sum, zero_add, abs_mul, abs_of_nonneg (scale i fresh).1]
      calc
        z i * |g i| ≤ z i := mul_le_of_le_one_right (scale i fresh).1 (terminal i fresh independent max)
        _ ≤ M := (scale i fresh).2
        _ ≤ M ^ (N + 1) := by simpa only [pow_one] using pow_le_pow_right₀ hM (by omega : 1 ≤ N + 1)

#print axioms prepared_fresh_partial_upper

end Hilbert16.CleanRoom.Route
