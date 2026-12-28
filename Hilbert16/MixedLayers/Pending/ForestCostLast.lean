import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
/-!
# The gap after the inserted latest event
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem insertRoots_length {S : MixedSpec} {r k a : ℕ}
    (slot : Fin (k + 1)) (F : MixedForest S r (k + a)) :
    (insertRoots F slot a).length = k + 1 := by
  have hslot : slot.val ≤ k := by omega
  simp [insertRoots, F.roots_length]
  omega

private theorem list_sum_map_zero {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ x, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [hf x, ih]

private theorem insertIndex_rightSum {S : MixedSpec} {r m : ℕ}
    (F : MixedForest S r m) (μ : MixedFastIndex S) (b : Bool) :
    (∑ p : Fin (r + 1), mixedRightCost S b (insertIndex F μ p)) =
      (∑ p : Fin r, mixedRightCost S b (F.index p)) + mixedRightCost S b μ := by
  rw [Fin.sum_univ_castSucc]
  simp [insertIndex]

private def mixedChildCostAtLastGap {r : ℕ} (p : Fin (r + 1))
    (child : Option (Fin (r + 1))) : ℚ :=
  match child with
  | none => if r + 1 ≤ p.val then (1 : ℚ) else 0
  | some i => if i.val < r + 1 ∧ r + 1 ≤ p.val then (1 : ℚ) else 0

/- Proof sketch. Unfold `MixedForest.cost`, `MixedForest.insert`. For the last gap
`(last (r + 1)).val = r + 1 ≤ p.val` is false for every event, so all events contribute their
right costs; `Fin.sum_univ_castSucc` and `insertIndex` split them into those of `F` and of
`e.1.1`. Homogeneous part: every child term needs `r + 1 ≤ parent.val`, false, so it is `0`;
every root contributes `1` (`none` by definition, `some i` as `i.val < r + 1`), and there are
`k + 1` roots (`insert_valid`, `List.map_const'`-type reasoning or induction, `List.sum_replicate`). -/
private abbrev insertCostAtLast {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) : ℚ × ℚ :=
  ((∑ p : Fin (r + 1), if r + 1 ≤ p.val then mixedLeftCost S false (insertIndex F e.1.1 p)
      else mixedRightCost S false (insertIndex F e.1.1 p)),
    (∑ p : Fin (r + 1), if r + 1 ≤ p.val then mixedLeftCost S true (insertIndex F e.1.1 p)
      else mixedRightCost S true (insertIndex F e.1.1 p)) +
      if S.damped then
        ((insertRoots F slot e.2).map (fun root : Option (Fin (r + 1)) =>
          @MixedForest.homogeneousCost.match_1 (r + 1) (fun _ => ℚ) root
            (fun _ => (1 : ℚ)) (fun i => if i.val < r + 1 then 1 else 0))).sum +
          ∑ parent : Fin (r + 1), ((insertChildren F slot e.2 parent).map
            (fun child : Option (Fin (r + 1)) =>
              @MixedForest.homogeneousCost.match_1 (r + 1) (fun _ => ℚ) child
                (fun _ => if r + 1 ≤ parent.val then (1 : ℚ) else 0)
                (fun i => if i.val < r + 1 ∧ r + 1 ≤ parent.val then 1 else 0))).sum
      else 0)

private theorem cost_insert_last_explicit {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) :
    insertCostAtLast slot e F =
      ((∑ p, mixedRightCost S false (F.index p)) + mixedRightCost S false e.1.1,
        (∑ p, mixedRightCost S true (F.index p)) + mixedRightCost S true e.1.1 +
          if S.damped then ((k : ℚ) + 1) else 0) := by
  simp only [insertCostAtLast, Prod.mk.injEq]
  have hgap (p : Fin (r + 1)) : ¬ r + 1 ≤ p.val := Nat.not_le_of_gt p.isLt
  have hroot (roots : List (Option (Fin (r + 1)))) :
      (roots.map (fun (root : Option (Fin (r + 1))) => match root with
        | none => (1 : ℚ)
        | some i => if i.val < r + 1 then (1 : ℚ) else 0)).sum =
        (roots.length : ℚ) := by
    induction roots with
    | nil => simp
    | cons root roots ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hhead : (match root with
          | none => (1 : ℚ)
          | some i => if i.val < r + 1 then (1 : ℚ) else 0) = 1 := by
        cases root with
        | none => rfl
        | some i => simp [i.isLt]
      rw [hhead, ih]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
  have hroots := hroot (insertRoots F slot e.2)
  have hchildTerm (p : Fin (r + 1)) (child : Option (Fin (r + 1))) :
      mixedChildCostAtLastGap p child = 0 := by
    have hp : ¬ r + 1 ≤ p.val := Nat.not_le_of_gt p.isLt
    cases child <;> simp [mixedChildCostAtLastGap, hp]
  have hchildren :
      (∑ p : Fin (r + 1), ((insertChildren F slot e.2 p).map
        (fun child : Option (Fin (r + 1)) => match child with
          | none => if r + 1 ≤ p.val then (1 : ℚ) else 0
          | some i => if i.val < r + 1 ∧ r + 1 ≤ p.val then (1 : ℚ) else 0)).sum) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    apply list_sum_map_zero
    intro child
    simpa [mixedChildCostAtLastGap] using hchildTerm p child
  have hhomogeneous :
      ((insertRoots F slot e.2).map (fun (root : Option (Fin (r + 1))) => match root with
        | none => (1 : ℚ)
        | some i => if i.val < r + 1 then (1 : ℚ) else 0)).sum +
        (∑ parent : Fin (r + 1), ((insertChildren F slot e.2 parent).map
          (fun child : Option (Fin (r + 1)) => match child with
            | none => if r + 1 ≤ parent.val then (1 : ℚ) else 0
            | some i => if i.val < r + 1 ∧ r + 1 ≤ parent.val then (1 : ℚ) else 0)).sum) =
          ((k : ℚ) + 1) := by
    calc
      _ = ((insertRoots F slot e.2).length : ℚ) + 0 :=
        congrArg₂ (fun a b : ℚ => a + b) hroots hchildren
      _ = _ := by rw [insertRoots_length slot F]; push_cast; ring
  constructor
  · calc
      _ = (∑ p : Fin (r + 1), mixedRightCost S false (insertIndex F e.1.1 p)) := by
        apply Finset.sum_congr rfl
        intro p _
        simp [hgap p]
      _ = _ := insertIndex_rightSum F e.1.1 false
  · calc
      _ = ((∑ p : Fin (r + 1), mixedRightCost S true (insertIndex F e.1.1 p)) +
          (if S.damped then ((k : ℚ) + 1) else 0)) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro p _
          simp [hgap p]
        · by_cases hd : S.damped = true
          · simp only [if_pos hd]
            convert hhomogeneous using 1
            all_goals
              congr 1
              · induction insertRoots F slot e.2 with
                | nil => rfl
                | cons root roots ih =>
                  simp only [List.map_cons, List.sum_cons]
                  congr 1
                  · cases root <;> rfl
              · apply Finset.sum_congr rfl
                intro parent _
                induction insertChildren F slot e.2 parent with
                | nil => rfl
                | cons child children ih =>
                  simp only [List.map_cons, List.sum_cons]
                  congr 1
                  · cases child <;> rfl
          · simp [hd]
      _ = _ := by rw [insertIndex_rightSum F e.1.1 true]

/-- After the inserted latest event the last gap carries all right costs and, in the
damped model, the `k + 1` root propagators. -/
theorem MixedForest.cost_insert_last {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) :
    (MixedForest.insert slot e F).cost (Fin.last (r + 1)) =
      ((∑ p, mixedRightCost S false (F.index p)) + mixedRightCost S false e.1.1,
        (∑ p, mixedRightCost S true (F.index p)) + mixedRightCost S true e.1.1 +
          if S.damped then ((k : ℚ) + 1) else 0) := by
  exact cost_insert_last_explicit slot e F

end Hilbert16.MixedLayers
