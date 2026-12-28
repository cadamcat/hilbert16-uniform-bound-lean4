import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Tools.ResidualGraphOrder
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
/-! # A normalized chain with the retained scale derivatives fixed

The fresh dependent nodes have consecutive unit-modulus edges.
The final derivative is supplied either by a fresh free coordinate
or by an affine ordinary background. At scale values at least one,
every fresh scale derivative has magnitude at least one.
Source: `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Set Hilbert16.Blueprint Hilbert16.CleanRoom

variable {m k : ℕ} {F : FlagSignature m k} {S : Set (Fin m)}
  {last : Option (Fin k)} (graph : ResidualGraph F S last)

/-- The successor is unique among the fresh nodes. -/
theorem nextAdded.unique {i j l : Fin m} (h : nextAdded S i j) (g : nextAdded S i l) : j = l := by
  rcases lt_trichotomy j l with lt | eq | lt
  · exact (h.2.1 (g.2.2.2 _ h.2.2.1 lt)).elim
  · exact eq
  · exact (g.2.1 (h.2.2.2 _ g.2.2.1 lt)).elim

/-- A fresh node with a fresh node above it in scale order has a
unique immediate fresh successor. -/
theorem nextAdded.exists {i : Fin m} (hi : i ∉ S) (later : ∃ j, j ∉ S ∧ i < j) :
    ∃ j, nextAdded S i j := by
  classical
  let candidates := Finset.univ.filter fun j : Fin m => j ∉ S ∧ i < j
  have nonempty : candidates.Nonempty := by
    obtain ⟨j,hj,hij⟩ := later
    exact ⟨j,by simp [candidates,hj,hij]⟩
  let j := candidates.min' nonempty
  have mem := Finset.min'_mem candidates nonempty
  have h : j ∉ S ∧ i < j := (Finset.mem_filter.mp mem).2
  refine ⟨j,hi,h.1,h.2,?_⟩
  intro t hit htj
  by_contra ht
  have tm : t ∈ candidates := by simp [candidates,ht,hit]
  exact (not_lt_of_ge (Finset.min'_le candidates t tm)) htj

/-- Direct triangular induction with no contribution from retained
scale derivatives. -/
theorem ResidualGraph.fresh_partial_lower (graph : ResidualGraph F S last) {z d g : Space m}
    (scale : ∀ i, 1 ≤ z i) (old : ∀ i ∈ S, d i = 0)
    (free : ∀ j, F.freeNode j ∉ S → 1 ≤ |d (F.freeNode j)|)
    (rows : ∀ i, i ∉ range F.freeNode →
      d i = z i * ((∑ j, F.coefficient i j * d j) + g i))
    (background : ∀ i, i ∉ S → i ∉ range F.freeNode →
      (∀ j, j ∉ S → j ≤ i) → 1 ≤ |g i|)
    (zero : ∀ i, i ∉ S → i ∉ range F.freeNode →
      (∃ j, j ∉ S ∧ i < j) → g i = 0) :
    ∀ i, i ∉ S → 1 ≤ |d i| := by
  classical
  suffices ∀ r : ℕ, ∀ i : Fin m, m ≤ i.val+r → i ∉ S → 1 ≤ |d i| from
    fun i hi => this m i (by omega) hi
  intro r
  induction r with
  | zero => intro i hi; omega
  | succ r ih =>
    intro i hi fresh
    by_cases independent : i ∈ range F.freeNode
    · obtain ⟨j,rfl⟩ := independent
      exact free j fresh
    have dep : i ∉ range F.freeNode := independent
    by_cases later : ∃ j, j ∉ S ∧ i < j
    · obtain ⟨j,next⟩ := nextAdded.exists fresh later
      have sum : (∑ l, F.coefficient i l * d l) = F.coefficient i j * d j := by
        apply Finset.sum_eq_single j
        · intro l _ ne
          by_cases kept : l ∈ S
          · rw [old l kept,mul_zero]
          have no : ¬ nextAdded S i l := fun e => ne (e.unique next)
          rw [(graph.2.2 i l dep kept).2 no,zero_mul]
        · simp
      rw [rows i dep,sum,zero i fresh dep later,add_zero,abs_mul,
        abs_mul,(graph.2.2 i j dep next.2.1).1 next,one_mul,abs_of_nonneg (by linarith [scale i])]
      have lower := ih j (by have := next.2.2.1; omega) next.2.1
      exact one_le_mul_of_one_le_of_one_le (scale i) lower
    · have max : ∀ j, j ∉ S → j ≤ i := fun j hj => le_of_not_gt fun h => later ⟨j,hj,h⟩
      have sum : (∑ l, F.coefficient i l * d l) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        by_cases kept : l ∈ S
        · rw [old l kept,mul_zero]
        have no : ¬ nextAdded S i l := fun e => later ⟨l,kept,e.2.2.1⟩
        rw [(graph.2.2 i l dep kept).2 no,zero_mul]
      rw [rows i dep,sum,zero_add,abs_mul,abs_of_nonneg (by linarith [scale i])]
      exact one_le_mul_of_one_le_of_one_le (scale i) (background i fresh dep max)

#print axioms nextAdded.exists
#print axioms ResidualGraph.fresh_partial_lower

end Hilbert16.FlagSequences
