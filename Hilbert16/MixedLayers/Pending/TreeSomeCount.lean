import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Every nonroot event is a child exactly once
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem sum_fin_succ_lt (n : ℕ) :
    ∑ c : Fin n, (if c.val + 1 < n then 1 else 0) = n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [show (∑ c : Fin n, (if c.val + 2 < n + 1 then 1 else 0)) =
          ∑ c : Fin n, (if c.val + 1 < n then 1 else 0) by
        apply Finset.sum_congr rfl
        intro c hc
        have hcond : c.val + 2 < n + 1 ↔ c.val + 1 < n := by omega
        simp [hcond]]
      rw [ih]
      by_cases h : 1 < n + 1 <;> simp [h] <;> omega

/- Proof sketch. Swap the sums (`Finset.sum_comm`) and use `T.occurrence`: the inner
sum over parents is `if c.val + 1 < T.eventCount then 1 else 0`. The number of
`c : Fin T.eventCount` with `c.val + 1 < T.eventCount` is `T.eventCount - 1`
(`Finset.sum_boole`, `Fin.card_filter_lt`-style count, or induction via
`Fin.sum_univ_castSucc`: only the last label fails). -/
/-- The `some` entries of all children lists of an ordered tree number one
less than its events. -/
theorem OrderedMixedTree.sum_count_some {S : MixedSpec} (T : OrderedMixedTree S) :
    ∑ e, ∑ c : Fin T.eventCount, (T.children e).count (some c) = T.eventCount - 1 := by
  rw [Finset.sum_comm]
  simp_rw [T.occurrence]
  exact sum_fin_succ_lt T.eventCount

end Hilbert16.MixedLayers
