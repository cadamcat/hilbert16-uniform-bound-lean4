import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawOwningWords
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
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

/-- Zero completion leaves the entire paired array exact. -/
theorem zeroCompletedTree_array (T : PacketTree m n b) :
    (zeroCompletedTree T).array = T.array := rfl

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

/-- A nonnegative-budget truncation needs only its zero term inserted.
The original cutoff and every original nonzero term stay fixed. -/
def zeroCompletedTruncation (T : PacketTree m n b) {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} (S : PrefixTruncation T sign j α M) (hM : 0 ≤ M) :
    PrefixTruncation (zeroCompletedTree T) sign j α M where
  cutoff := S.cutoff
  deeper := S.deeper
  terms := insert 0 S.terms
  exact_terms := by
    intro a
    change a ∈ insert 0 S.terms ↔ (a ∈ T.children sign j α ∨ a = 0) ∧ a < S.cutoff
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | ha)
      · exact ⟨Or.inr rfl, hM.trans_lt S.deeper⟩
      · have h := (S.exact_terms a).mp ha
        exact ⟨Or.inl h.1, h.2⟩
    · rintro ⟨ha | rfl, hcut⟩
      · exact Or.inr ((S.exact_terms a).mpr ⟨ha, hcut⟩)
      · exact Or.inl rfl

/-- The completed truncation has exactly the original strictly positive
terms; no contribution from a positive child has been deleted. -/
theorem zeroCompletedTruncation_positive (T : PacketTree m n b) {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} (S : PrefixTruncation T sign j α M) (hM : 0 ≤ M) :
    (zeroCompletedTruncation T S hM).terms.filter (0 < ·) = S.terms.filter (0 < ·) := by
  classical
  ext a
  simp only [zeroCompletedTruncation, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | ha, hpos⟩
    · exact (lt_irrefl 0 hpos).elim
    · exact ⟨ha, hpos⟩
  · rintro ⟨ha, hpos⟩
    exact ⟨Or.inr ha, hpos⟩

end Hilbert16.AnalyticOperations
