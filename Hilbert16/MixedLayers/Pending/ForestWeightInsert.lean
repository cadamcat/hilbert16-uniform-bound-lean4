import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
/-!
# Weight of a forest after inserting a latest event
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem count_none_liftSlot {r : ℕ} (l : List (Option (Fin r))) :
    (l.map liftSlot).count none = l.count none := by
  have hinj : Function.Injective (liftSlot : Option (Fin r) → Option (Fin (r + 1))) := by
    intro a b h
    cases a <;> cases b <;> simp [liftSlot] at h ⊢
    all_goals assumption
  simpa [liftSlot] using List.count_map_of_injective l liftSlot hinj none

private theorem count_none_slot_partition {α : Type*} (l : List (Option α))
    [BEq α] [LawfulBEq α] (slot arity : ℕ) :
    (l.take slot).count none + (l.drop (slot + arity)).count none +
      ((l.drop slot).take arity).count none = l.count none := by
  have htail : (l.drop slot).take arity ++ l.drop (slot + arity) = l.drop slot := by
    calc
      (l.drop slot).take arity ++ l.drop (slot + arity) =
          (l.drop slot).take arity ++ (l.drop slot).drop arity := by
            simp [List.drop_drop]
      _ = l.drop slot := List.take_append_drop arity (l.drop slot)
  have hparts : l.take slot ++ ((l.drop slot).take arity ++ l.drop (slot + arity)) = l := by
    rw [htail]
    exact List.take_append_drop slot l
  have hcounts := congrArg (fun xs : List (Option α) => xs.count none) hparts
  simpa only [List.count_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcounts

private theorem new_children_length {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) :
    ((F.roots.drop slot).take e.2).length = e.2 := by
  have hslot : (slot : ℕ) ≤ k := Nat.le_of_lt_succ slot.isLt
  have hdrop : e.2 ≤ k + e.2 - slot := by omega
  rw [List.length_take, List.length_drop, F.roots_length]
  exact Nat.min_eq_left hdrop

private theorem inputCount_insert {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) :
    (MixedForest.insert slot e F).inputCount = F.inputCount := by
  unfold MixedForest.inputCount
  change (∑ p : Fin (r + 1), (insertChildren F slot e.2 p).count none) +
      (insertRoots F slot e.2).count none =
    (∑ p : Fin r, (F.children p).count none) + F.roots.count none
  have hchildren :
      (∑ p : Fin (r + 1), (insertChildren F slot e.2 p).count none) =
        (∑ p : Fin r, (F.children p).count none) +
          ((F.roots.drop slot).take e.2).count none := by
    rw [Fin.sum_univ_castSucc]
    simp only [insertChildren, Fin.lastCases_castSucc, Fin.lastCases_last,
      count_none_liftSlot]
  have hroots :
      (insertRoots F slot e.2).count none +
          ((F.roots.drop slot).take e.2).count none = F.roots.count none := by
    unfold insertRoots
    rw [List.count_append]
    have hcons : (some (Fin.last r) :: (F.roots.drop (slot + e.2)).map liftSlot).count none =
        ((F.roots.drop (slot + e.2)).map liftSlot).count none := by simp
    rw [hcons]
    rw [count_none_liftSlot, count_none_liftSlot]
    exact count_none_slot_partition F.roots slot e.2
  rw [hchildren]
  omega

/- Proof sketch. The input count is preserved because `liftSlot` is injective and sends `none`
to `none`, so `List.count_map_of_injective` preserves the number of input leaves. The new event's
children come from `(drop slot F.roots).take e.2`; the remaining roots are the lifted prefix,
`some (last r)`, and the lifted suffix. The list take/drop partition therefore preserves the
total number of `none` entries. For the product, `Fin.prod_univ_castSucc` splits off the new
event. Each `i.castSucc` keeps its index and child length, while the last event has index `e.1.1`
and `e.2` children by the root length and `slot ≤ k`. -/
/-- Inserting a latest event multiplies the weight by its coefficient and monomial. -/
theorem MixedForest.weight_insert {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) (x : MixedCoefficientPoint S) :
    (MixedForest.insert slot e F).weight x = F.weight x *
      (mixedEventCoefficient S e.1.1 e.2 x * fastMonomial (Fin.append x.1 x.2.1) e.1.1) := by
  have hlen := new_children_length slot e F
  unfold MixedForest.weight
  rw [inputCount_insert]
  rw [Fin.prod_univ_castSucc]
  simp only [MixedForest.insert, insertIndex, insertChildren, Fin.lastCases_castSucc,
    Fin.lastCases_last, List.length_map]
  rw [hlen]
  ac_rfl

end Hilbert16.MixedLayers
