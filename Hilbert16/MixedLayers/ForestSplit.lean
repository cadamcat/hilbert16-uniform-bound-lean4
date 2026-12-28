import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.CarlemanBasic
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ForestInsertRemove
import Hilbert16.MixedLayers.Pending.ForestRemoveInsert
/-!
# The latest-event split of ordered mixed forests
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

/-- All ordered forests with `k` root slots. -/
abbrev MixedForests (S : MixedSpec) (k : ℕ) := (r : ℕ) × MixedForest S r k

/-- Removing the latest event is a bijection. -/
def MixedForest.removeEquiv (r k : ℕ) :
    MixedForest S (r + 1) (k + 1) ≃ (_ : Fin (k + 1)) × (e : MixedEventLabel S) × MixedForest S r (k + e.2) where
  toFun := MixedForest.remove
  invFun x := MixedForest.insert x.1 x.2.1 x.2.2
  left_inv G := MixedForest.insert_remove G
  right_inv x := by
    obtain ⟨slot, e, F⟩ := x
    exact MixedForest.remove_insert slot e F

/-- Forests without events with `k + 1` slots exist exactly in the damped model. -/
def MixedForest.leafEquiv (k : ℕ) :
    MixedForest S 0 (k + 1) ≃ {_u : Unit // S.damped = true} where
  toFun G := ⟨(), G.leaves_allowed⟩
  invFun u := MixedForest.leaves (k + 1) (Or.inl u.2)
  left_inv G := (G.eq_leaves (Or.inl G.leaves_allowed)).symm
  right_inv u := rfl

/-- The latest-event split of all ordered mixed forests. -/
def mixedForestSplit (S : MixedSpec) :
    LatestEventSplit (MixedEventLabel S) Prod.snd S.damped (MixedForests S) where
  events F := F.1
  zero :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, MixedForest.leaves 0 (Or.inr rfl)⟩
      left_inv := by
        rintro ⟨r, G⟩
        cases r with
        | zero => exact congrArg (Sigma.mk 0) (G.eq_leaves (Or.inr rfl)).symm
        | succ r => exact (G.no_event_of_no_root).elim
      right_inv := fun _ => rfl }
  split k :=
    (Equiv.sigmaNatSucc (fun r => MixedForest S r (k + 1))).trans
      (Equiv.sumCongr (MixedForest.leafEquiv k)
        ((Equiv.sigmaCongrRight (fun r => MixedForest.removeEquiv r k)).trans
          { toFun := fun x => ⟨x.2.1, x.2.2.1, x.1, x.2.2.2⟩
            invFun := fun x => ⟨x.2.2.1, x.1, x.2.1, x.2.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }))
  events_leaf k u := rfl
  events_event k slot e F := rfl

instance (r k : ℕ) : Countable (MixedForest S r k) := by
  have : Function.Injective (fun G : MixedForest S r k => (G.index, G.children, G.roots)) := by
    intro G H h
    simp only [Prod.mk.injEq] at h
    exact MixedForest.ext h.1 h.2.1 h.2.2
  exact this.countable

end Hilbert16.MixedLayers
