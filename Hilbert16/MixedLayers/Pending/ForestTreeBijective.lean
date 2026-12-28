import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestTrees
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ForestRootsOne
/-!
# Ordered trees correspond to forests with one root slot
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Injective: from `F.2.toTree = G.2.toTree` the event counts give `F.1 = G.1`
(`OrderedMixedTree.mk.injEq`, `Nat.succ_injective`); after `subst`, index and children agree
(`eq_of_heq`), and both root lists are `[some (last r)]` by `MixedForest.one_root`; conclude
with `MixedForest.ext` and `Sigma.ext`. Surjective: for a tree `T` with `T.eventCount = n`,
`n = r + 1` by `T.event_positive`; `rcases T` and `subst` to get index, children and proofs on
`Fin (r + 1)`; build the forest with roots `[some (last r)]`: length `1`; chronological from
the tree; occurrence: the roots count is `1` exactly at `last r`, so add it to the tree's
`if child.val + 1 < r + 1 then 1 else 0` (`Fin.val_last`, `Fin.val_lt_last`, `Fin.ext_iff`);
no undamped input: `none ∉ [some _]`; fast events from the tree. Its `toTree` is `T` by `rfl`
(structure eta). -/
/-- Forests with one root slot and at least one event are exactly the ordered trees. -/
theorem mixedForest_toTree_bijective (S : MixedSpec) :
    Function.Bijective (fun F : (r : ℕ) × MixedForest S (r + 1) 1 => F.2.toTree) := by
  constructor
  · intro ⟨r₁, F₁⟩ ⟨r₂, F₂⟩ h
    dsimp at h
    have hr_succ : F₁.toTree.eventCount = F₂.toTree.eventCount :=
      congrArg OrderedMixedTree.eventCount h
    have hr : r₁ = r₂ := Nat.succ.inj hr_succ
    subst hr
    have h_roots : F₁.roots = F₂.roots := by
      rw [F₁.one_root.1, F₂.one_root.1]
    cases F₁
    cases F₂
    dsimp [MixedForest.toTree] at h
    injection h with _ h_index h_children
    dsimp at h_roots
    subst h_index
    subst h_children
    subst h_roots
    rfl
  · intro T
    rcases T with ⟨n, hn, index, children, chronological, occurrence, no_undamped_input, fast_event⟩
    cases n with
    | zero => cases hn
    | succ r =>
      refine ⟨⟨r, {
        index := index
        children := children
        roots := [some (Fin.last r)]
        roots_length := rfl
        chronological := chronological
        occurrence := ?_
        no_undamped_input := ?_
        fast_event := fast_event
      }⟩, ?_⟩
      · intro child
        rw [occurrence child]
        by_cases hlast : child = Fin.last r
        · subst hlast
          simp
        · have hval_lt : child.val < r := by
            by_contra hge
            have hle : child.val ≤ r := Nat.le_of_lt_succ child.isLt
            have heq : child.val = r := Nat.le_antisymm hle (not_lt.mp hge)
            exact hlast (Fin.ext (heq.trans (Fin.val_last r).symm))
          have hlt : child.val + 1 < r + 1 := Nat.succ_lt_succ hval_lt
          have hcount : [some (Fin.last r)].count (some child) = 0 := by
            apply List.count_eq_zero.mpr
            simp [hlast]
          simp [hlt, hcount]
      · intro hd
        refine ⟨no_undamped_input hd, by simp⟩
      · rfl

end Hilbert16.MixedLayers

