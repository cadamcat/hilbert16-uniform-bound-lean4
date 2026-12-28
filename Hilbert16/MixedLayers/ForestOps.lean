import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ForestInsertValid
import Hilbert16.MixedLayers.Pending.ForestRemoveValid
/-!
# Insertion and removal of the latest event
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : MixedSpec}

/-- Insert a new latest event with label `e` in root slot `slot`; it takes the
`e.2` slots from `slot` on as its children. -/
def MixedForest.insert {r k : ℕ} (slot : Fin (k + 1)) (e : MixedEventLabel S)
    (F : MixedForest S r (k + e.2)) : MixedForest S (r + 1) (k + 1) where
  index := insertIndex F e.1.1
  children := insertChildren F slot e.2
  roots := insertRoots F slot e.2
  roots_length := (insert_valid slot e.2 F).1
  chronological := (insert_valid slot e.2 F).2.1
  occurrence := (insert_valid slot e.2 F).2.2.1
  no_undamped_input := (insert_valid slot e.2 F).2.2.2
  fast_event := by
    intro parent
    induction parent using Fin.lastCases with
    | last => simpa [insertIndex] using e.1.2
    | cast i => simpa [insertIndex] using F.fast_event i

/-- Remove the latest event: its root slot, its label, and the remaining forest. -/
def MixedForest.remove {r k : ℕ} (G : MixedForest S (r + 1) (k + 1)) :
    (_ : Fin (k + 1)) × (e : MixedEventLabel S) × MixedForest S r (k + e.2) :=
  ⟨⟨latestSlot G, (remove_valid G).1⟩, latestLabel G,
    { index := removeIndex G
      children := removeChildren G
      roots := removeRoots G
      roots_length := (remove_valid G).2.1
      chronological := (remove_valid G).2.2.1
      occurrence := (remove_valid G).2.2.2.1
      no_undamped_input := (remove_valid G).2.2.2.2
      fast_event := fun i => G.fast_event i.castSucc }⟩

/-- A forest without root slots has no event: the latest event would be a root. -/
theorem MixedForest.no_event_of_no_root {r : ℕ} (G : MixedForest S (r + 1) 0) : False := by
  have h := G.occurrence (Fin.last r)
  have hroots : G.roots = [] := List.eq_nil_of_length_eq_zero G.roots_length
  have hchild : ∀ parent, (G.children parent).count (some (Fin.last r)) = 0 := by
    intro parent
    apply List.count_eq_zero.mpr
    intro hmem
    exact absurd (G.chronological parent _ hmem) (not_lt.mpr (Fin.le_last parent))
  simp [hroots, hchild] at h

/-- The forest with `k` input-leaf slots and no event (damped model, or `k = 0`). -/
def MixedForest.leaves (k : ℕ) (h : S.damped = true ∨ k = 0) : MixedForest S 0 k where
  index := Fin.elim0
  children := Fin.elim0
  roots := List.replicate k none
  roots_length := List.length_replicate
  chronological := fun parent => Fin.elim0 parent
  occurrence := fun child => Fin.elim0 child
  no_undamped_input := by
    intro hd
    refine ⟨fun parent => Fin.elim0 parent, ?_⟩
    rcases h with h | h
    · simp [h] at hd
    · simp [h]
  fast_event := fun parent => Fin.elim0 parent

theorem MixedForest.eq_leaves {k : ℕ} (G : MixedForest S 0 k) (h : S.damped = true ∨ k = 0) :
    G = MixedForest.leaves k h := by
  ext1
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i
  · apply List.eq_replicate_iff.mpr
    refine ⟨G.roots_length, fun b _ => ?_⟩
    rcases b with _ | b
    · rfl
    · exact Fin.elim0 b

theorem MixedForest.leaves_allowed {k : ℕ} (G : MixedForest S 0 (k + 1)) : S.damped = true := by
  by_contra hd
  have hd' : S.damped = false := by simpa using hd
  have hnone := (G.no_undamped_input hd').2
  have hlen := G.roots_length
  rcases hG : G.roots with _ | ⟨b, l⟩
  · simp [hG] at hlen
  · rcases b with _ | b
    · exact hnone (by simp [hG])
    · exact Fin.elim0 b

end Hilbert16.MixedLayers
