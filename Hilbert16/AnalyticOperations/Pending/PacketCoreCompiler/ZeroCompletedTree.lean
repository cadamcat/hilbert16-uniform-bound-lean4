import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawOwningWords
/-! # Retaining zero paths without changing coefficient arrays -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {m n : ℕ} {b : Space n}

/-- Add the zero child at every prefix, including prefixes with a zero
terminal subtree. All original children and formal coefficients remain. -/
def zeroCompletedTree (T : PacketTree m n b) : PacketTree m n b where
  children sign j α := T.children sign j α ∪ {0}
  children_left_finite sign j α M := by
    rw [union_inter_distrib_right]
    exact (T.children_left_finite sign j α M).union
      ((finite_singleton 0).subset inter_subset_left)
  array := T.array
  absent_leaf sign ν j hν := T.absent_leaf sign ν j (fun h => hν (Or.inl h))

/-- Every original reachable prefix is still reachable. -/
theorem zeroCompletedTree_reachable (T : PacketTree m n b) (sign : Bool)
    {d : ℕ} (hd : d ≤ m) {α : Space d} (hα : reachableRawPrefix T sign hd α) :
    reachableRawPrefix (zeroCompletedTree T) sign hd α := fun i => Or.inl (hα i)

/-- Every preceding zero path is reachable after completion, regardless
of whether any original zero child was retained. -/
theorem zeroCompletedTree_zero_reachable (T : PacketTree m n b) (sign : Bool)
    {d : ℕ} (hd : d ≤ m) :
    reachableRawPrefix (zeroCompletedTree T) sign hd (0 : Space d) := fun _ => Or.inr rfl

/-- At an owning zero prefix, completion keeps precisely the original
current children and the zero child, without an earlier reachability guard. -/
theorem zeroCompletedTree_owning_reachable_iff (T : PacketTree m n b) (sign : Bool)
    (j : Fin m) (a : ℝ) :
    reachableRawPrefix (zeroCompletedTree T) sign (by omega : j.val + 1 ≤ m)
      (Fin.snoc 0 a) ↔ a ∈ T.children sign j 0 ∨ a = 0 := by
  rw [reachableRawPrefix_snoc_iff]
  exact ⟨fun h => h.2, fun h => ⟨zeroCompletedTree_zero_reachable T sign _, h⟩⟩

end Hilbert16.AnalyticOperations
