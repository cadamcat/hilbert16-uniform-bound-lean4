import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
/-!
# Gap costs before the inserted latest event
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. Unfold `MixedForest.cost`, `MixedForest.insert`, `insertIndex`; split the sums
over `Fin (r + 1)` by `Fin.sum_univ_castSucc`. Earlier events `p.castSucc`: `g.castSucc ≤
p.castSucc ↔ g ≤ p`, same index. The new event `last r` has `g.val ≤ r`, so it contributes its
left costs. Homogeneous part (`MixedForest.homogeneousCost`): earlier events' children are
lifted (`liftSlot` keeps `none` and maps `some i` to `some i.castSucc` with the same value), so
their terms agree (`List.map_map`). The new roots are lifted `take slot F.roots`,
`some (last r)` and lifted `drop (slot + e.2) F.roots`: `some (last r)` contributes `0` since
`r < g.val` is false; the middle segment `(drop slot F.roots).take e.2` is now the new event's
children list, where each `none` contributes `1` (as `g.val ≤ r`) and each `some i` contributes
`if i < g then 1 else 0` (as `g.val ≤ r`), exactly its former root contribution. Reassemble with
`List.take_append_drop`, `List.drop_drop`, `List.map_append`, `List.sum_append`. -/
private theorem MixedForest.homogeneousCost_insert_castSucc {S : MixedSpec} {r k : ℕ}
    (slot : Fin (k + 1)) (e : MixedEventLabel S) (F : MixedForest S r (k + e.2))
    (g : Fin (r + 1)) :
    (MixedForest.insert slot e F).homogeneousCost g.castSucc = F.homogeneousCost g := by
  classical
  have hg : g.val ≤ r := by omega
  have hrg : ¬ r < g.val := by omega
  let rootOld : Option (Fin r) → ℚ := fun root =>
    MixedForest.homogeneousCost.match_1 (motive := fun _ => ℚ) root
      (fun _ => 1) (fun i => if (i : ℕ) < (g : ℕ) then 1 else 0)
  let rootNew : Option (Fin (r + 1)) → ℚ := fun root =>
    MixedForest.homogeneousCost.match_1 (motive := fun _ => ℚ) root
      (fun _ => 1) (fun i => if (i : ℕ) < (g.castSucc : ℕ) then 1 else 0)
  let childOld : Fin r → Option (Fin r) → ℚ := fun parent child =>
    MixedForest.homogeneousCost.match_1 (motive := fun _ => ℚ) child
      (fun _ => if (g : ℕ) ≤ (parent : ℕ) then (1 : ℚ) else 0)
      (fun i => if (i : ℕ) < (g : ℕ) ∧ (g : ℕ) ≤ (parent : ℕ) then 1 else 0)
  let childNew : Fin (r + 1) → Option (Fin (r + 1)) → ℚ := fun parent child =>
    MixedForest.homogeneousCost.match_1 (motive := fun _ => ℚ) child
      (fun _ => if (g.castSucc : ℕ) ≤ (parent : ℕ) then (1 : ℚ) else 0)
      (fun i =>
        if (i : ℕ) < (g.castSucc : ℕ) ∧ (g.castSucc : ℕ) ≤ (parent : ℕ) then 1 else 0)
  have hrootFun : (fun root : Option (Fin r) => rootNew (liftSlot root)) = rootOld := by
    funext root
    cases root with
    | none => rfl
    | some i => rfl
  have hrootComp : rootNew ∘ liftSlot = rootOld := hrootFun
  have hchildFun (parent : Fin r) :
      (fun child : Option (Fin r) => childNew parent.castSucc (liftSlot child)) =
        childOld parent := by
    funext child
    cases child with
    | none => rfl
    | some i => rfl
  have hchildComp (parent : Fin r) : childNew parent.castSucc ∘ liftSlot = childOld parent :=
    hchildFun parent
  have hlastFun :
      (fun root : Option (Fin r) => childNew (Fin.last r) (liftSlot root)) = rootOld := by
    funext root
    cases root with
    | none =>
        change (if g.val ≤ r then 1 else 0) = 1
        simp [hg]
    | some i =>
        change (if i.val < g.val ∧ g.val ≤ r then 1 else 0) =
          (if i.val < g.val then 1 else 0)
        simp [hg]
  have hlastComp : childNew (Fin.last r) ∘ liftSlot = rootOld := hlastFun
  have hrootLast : rootNew (some (Fin.last r)) = 0 := by
    change (if r < g.val then 1 else 0) = 0
    simp [hrg]
  have hsplit :
      F.roots.take slot ++ (F.roots.drop slot).take e.2 ++ F.roots.drop (slot + e.2) = F.roots := by
    calc
      F.roots.take slot ++ (F.roots.drop slot).take e.2 ++ F.roots.drop (slot + e.2) =
          F.roots.take slot ++ ((F.roots.drop slot).take e.2 ++ F.roots.drop (slot + e.2)) := by
            rw [List.append_assoc]
      _ = F.roots.take slot ++ F.roots.drop slot := by rw [List.drop_take_append_drop]
      _ = F.roots := List.take_append_drop _ _
  have hsum : ((F.roots.take slot).map rootOld).sum +
      (((F.roots.drop slot).take e.2).map rootOld).sum +
      ((F.roots.drop (slot + e.2)).map rootOld).sum =
      (F.roots.map rootOld).sum := by
    have h := congrArg (fun roots : List (Option (Fin r)) => roots.map rootOld) hsplit
    have h' := congrArg List.sum h
    simpa only [List.map_append, List.sum_append] using h'
  have hrootMap (roots : List (Option (Fin r))) :
      ((roots.map liftSlot).map rootNew) = roots.map rootOld := by
    rw [List.map_map]
    exact congrArg (fun f : Option (Fin r) → ℚ => roots.map f) hrootComp
  have hchildMap (parent : Fin r) (children : List (Option (Fin r))) :
      ((children.map liftSlot).map (childNew parent.castSucc)) =
        children.map (childOld parent) := by
    rw [List.map_map]
    exact congrArg (fun f : Option (Fin r) → ℚ => children.map f) (hchildComp parent)
  have hlastMap (roots : List (Option (Fin r))) :
      ((roots.map liftSlot).map (childNew (Fin.last r))) = roots.map rootOld := by
    rw [List.map_map]
    exact congrArg (fun f : Option (Fin r) → ℚ => roots.map f) hlastComp
  have hrootsSum : ((insertRoots F slot e.2).map rootNew).sum =
      ((F.roots.take slot).map rootOld).sum +
        ((F.roots.drop (slot + e.2)).map rootOld).sum := by
    unfold insertRoots
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hrootMap, hrootLast, hrootMap]
    ring
  have hchildrenSum :
      (∑ parent : Fin r,
        ((insertChildren F slot e.2 parent.castSucc).map (childNew parent.castSucc)).sum) =
      ∑ parent : Fin r, ((F.children parent).map (childOld parent)).sum := by
    apply Finset.sum_congr rfl
    intro parent _
    simp only [insertChildren, Fin.lastCases_castSucc]
    exact congrArg List.sum (hchildMap parent (F.children parent))
  have hlastSum :
      ((insertChildren F slot e.2 (Fin.last r)).map (childNew (Fin.last r))).sum =
        (((F.roots.drop slot).take e.2).map rootOld).sum := by
    simp only [insertChildren, Fin.lastCases_last]
    exact congrArg List.sum (hlastMap ((F.roots.drop slot).take e.2))
  dsimp only [MixedForest.homogeneousCost.match_1, rootNew, rootOld,
    childNew, childOld] at hrootsSum hchildrenSum hlastSum hsum
  unfold MixedForest.homogeneousCost MixedForest.insert
  dsimp only [MixedForest.homogeneousCost.match_1]
  rw [hrootsSum]
  rw [Fin.sum_univ_castSucc]
  rw [hchildrenSum, hlastSum, ← hsum]
  ring

/-- Before the inserted latest event every gap gains the left costs of its index. -/
theorem MixedForest.cost_insert_castSucc {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) (g : Fin (r + 1)) :
    (MixedForest.insert slot e F).cost g.castSucc =
      ((F.cost g).1 + mixedLeftCost S false e.1.1, (F.cost g).2 + mixedLeftCost S true e.1.1) := by
  classical
  have hg : g.val ≤ r := by omega
  have hhom := MixedForest.homogeneousCost_insert_castSucc slot e F g
  rw [MixedForest.cost, MixedForest.cost, hhom]
  apply Prod.ext
  · simp [MixedForest.insert, insertIndex, Fin.sum_univ_castSucc, -Fin.val_fin_le, hg]
  · simp [MixedForest.insert, insertIndex, Fin.sum_univ_castSucc, -Fin.val_fin_le, hg]
    ring

end Hilbert16.MixedLayers
