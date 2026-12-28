import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
/-!
# Forests with one root slot are trees
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. `some (last r)` is never a child (`G.chronological`, `Fin.le_last`), so by
`G.occurrence (last r)` its count in `G.roots` is `1`. A list of length `1` is `[o]`
(`List.length_eq_one_iff`), and `[o].count (some (last r)) = 1` forces `o = some (last r)`
(`List.count_singleton`). For the occurrence identity: for `child = last r` both sides are `0`
(children counts vanish as above; the `if` is false); otherwise the roots count of
`some child` in `[some (last r)]` is `0` (`child ≠ last r`), so `G.occurrence child` gives `1`,
and `child.val + 1 < r + 1` holds (`Fin.val_lt_last`). -/
/-- A forest with one root slot has the latest event as its root, and every other event
occurs exactly once as a child. -/
theorem MixedForest.one_root {S : MixedSpec} {r : ℕ} (G : MixedForest S (r + 1) 1) :
    G.roots = [some (Fin.last r)] ∧
      ∀ child, (∑ parent, (G.children parent).count (some child)) =
        if child.val + 1 < r + 1 then 1 else 0 := by
  have hlastChild : ∀ parent, (G.children parent).count (some (Fin.last r)) = 0 := by
    intro parent
    apply List.count_eq_zero.mpr
    intro hmem
    exact absurd (G.chronological parent _ hmem) (not_lt.mpr (Fin.le_last parent))
  have hchildSum :
      (∑ parent, (G.children parent).count (some (Fin.last r))) = 0 := by
    simp [hlastChild]
  have hlastOccurrence := G.occurrence (Fin.last r)
  rw [hchildSum, zero_add] at hlastOccurrence
  obtain ⟨root, hrootList⟩ := List.length_eq_one_iff.mp G.roots_length
  have hroot : root = some (Fin.last r) := by
    have hrootMem : some (Fin.last r) ∈ G.roots := by
      by_contra hnot
      have hzero : G.roots.count (some (Fin.last r)) = 0 :=
        List.count_eq_zero.mpr hnot
      rw [hzero] at hlastOccurrence
      norm_num at hlastOccurrence
    have hrootMem' : some (Fin.last r) ∈ [root] := by
      simpa [hrootList] using hrootMem
    exact (List.mem_singleton.mp hrootMem').symm
  refine ⟨by simpa [hroot] using hrootList, ?_⟩
  intro child
  by_cases hlast : child = Fin.last r
  · subst child
    simp [hlastChild]
  · have hchildVal : child.val < r := by
      by_contra h
      have hle : child.val ≤ r := Nat.le_of_lt_succ child.isLt
      have heq : child.val = r := Nat.le_antisymm hle (Nat.le_of_not_gt h)
      exact hlast (Fin.ext heq)
    have hlt : child.val + 1 < r + 1 := Nat.succ_lt_succ hchildVal
    have hrootCount : G.roots.count (some child) = 0 := by
      apply List.count_eq_zero.mpr
      rw [hrootList, hroot]
      simp [hlast]
    have hoccurrence := G.occurrence child
    rw [hrootCount, Nat.add_zero] at hoccurrence
    simpa [hlt] using hoccurrence

end Hilbert16.MixedLayers
