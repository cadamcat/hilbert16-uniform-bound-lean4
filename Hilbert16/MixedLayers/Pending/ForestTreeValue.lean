import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.ForestTrees
import Hilbert16.MixedLayers.Forests
/-!
# The value of a one-slot forest at the final time is its tree term
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. Unfold `MixedForest.value`, `OrderedMixedTree.term`, `MixedForest.toTree`.
At `t = 1` the prefactor is `exp 0 = 1` (`sub_self`, `mul_zero`, `neg_zero`, `Real.exp_zero`)
and `L * 1 = L`. Weights agree: by `MixedForest.one_root`, `G.roots = [some (last r)]`, which
has no `none`, so `MixedForest.inputCount` is the tree's `inputCount`. Actions agree
(`MixedForest.actions`, `List.ofFn` congruence): the cost pairs differ only in the homogeneous
root term, `([some (last r)].map …).sum = if r < gap.val then 1 else 0`, which equals the tree's
`if gap.val = r + 1 then 1 else 0` for `gap : Fin (r + 2)` (`Fin.is_lt`, `omega`). -/
/-- At the final time the value of a one-slot forest is the term of its tree. -/
private theorem MixedForest.latest_root_eq {S : MixedSpec} {r : ℕ}
    (G : MixedForest S (r + 1) 1) : G.roots = [some (Fin.last r)] := by
  have hchild (parent : Fin (r + 1)) :
      (G.children parent).count (some (Fin.last r)) = 0 := by
    apply List.count_eq_zero.mpr
    intro hmem
    exact (not_lt.mpr (Fin.le_last parent)) (G.chronological parent _ hmem)
  have hchild_sum :
      (∑ parent, (G.children parent).count (some (Fin.last r))) = 0 := by
    simp [hchild]
  have hroot_count : G.roots.count (some (Fin.last r)) = 1 := by
    have h := G.occurrence (Fin.last r)
    rw [hchild_sum] at h
    simpa using h
  have hlen := G.roots_length
  rcases hr : G.roots with _ | ⟨a, tail⟩
  · simp [hr] at hlen
  · have htail_len : tail.length = 0 := by simpa [hr] using hlen
    have htail : tail = [] := List.eq_nil_of_length_eq_zero htail_len
    subst tail
    have hcount : ([a] : List (Option (Fin (r + 1)))).count
        (some (Fin.last r)) = 1 := by
      simpa [hr] using hroot_count
    have ha : a = some (Fin.last r) := by
      cases a with
      | none => simp at hcount
      | some i =>
          by_cases hi : i = Fin.last r
          · simp [hi]
          · simp [hi] at hcount
    simp [ha]

private theorem MixedForest.inputCount_eq_toTree {S : MixedSpec} {r : ℕ}
    (G : MixedForest S (r + 1) 1) : G.inputCount = G.toTree.inputCount := by
  change (∑ parent, (G.children parent).count none) + G.roots.count none =
    ∑ parent, (G.children parent).count none
  rw [MixedForest.latest_root_eq G]
  simp

private theorem MixedForest.homogeneousCost_eq_toTree {S : MixedSpec} {r : ℕ}
    (G : MixedForest S (r + 1) 1) (gap : Fin (r + 2)) :
    G.homogeneousCost gap = G.toTree.homogeneousCost gap := by
  have hroot := MixedForest.latest_root_eq G
  have hlast : (r < gap.val) ↔ gap.val = r + 1 := by omega
  unfold MixedForest.homogeneousCost OrderedMixedTree.homogeneousCost
  simp [MixedForest.toTree, hroot, hlast]
  apply congrArg (fun z : ℚ => (if gap.val = r + 1 then (1 : ℚ) else 0) + z)
  apply Finset.sum_congr rfl
  intro parent hp
  apply congrArg List.sum
  apply List.map_congr_left
  intro child hmem
  cases child <;> rfl

private theorem MixedForest.cost_eq_toTree {S : MixedSpec} {r : ℕ}
    (G : MixedForest S (r + 1) 1) (gap : Fin (r + 2)) :
    G.cost gap = G.toTree.cost gap := by
  unfold MixedForest.cost OrderedMixedTree.cost
  simp [MixedForest.toTree, MixedForest.homogeneousCost_eq_toTree G gap]
  constructor
  · apply Finset.sum_congr rfl
    intro parent hp
    simp
  · apply Finset.sum_congr rfl
    intro parent hp
    simp

theorem MixedForest.value_one_eq_term {S : MixedSpec} {r : ℕ} (G : MixedForest S (r + 1) 1)
    (L W : ℝ) (x : MixedCoefficientPoint S) :
    G.value L W x 1 = G.toTree.term (L : ℂ) (W : ℂ) x := by
  have hinput := MixedForest.inputCount_eq_toTree G
  have hweight : G.weight x = G.toTree.weight x := by
    unfold MixedForest.weight OrderedMixedTree.weight
    rw [hinput]
    rfl
  have hactions : G.actions L W = List.ofFn (fun j : Fin (r + 2) =>
      ((G.toTree.cost j).1 : ℂ) + ((W : ℂ) / (L : ℂ)) * ((G.toTree.cost j).2 : ℂ)) := by
    unfold MixedForest.actions
    apply congrArg List.ofFn
    funext j
    simp [MixedForest.cost_eq_toTree G j]
  have hprefactor :
      (Real.exp (-((∑ parent, mixedRightAction S L W (G.index parent)) *
        (1 - (1 : ℝ)))) : ℂ) = 1 := by
    simp
  change G.weight x *
      (Real.exp (-((∑ parent, mixedRightAction S L W (G.index parent)) *
        (1 - (1 : ℝ)))) : ℂ) *
      exponentialConvolution (G.actions L W) ((L * 1 : ℝ) : ℂ) =
    G.toTree.weight x *
      exponentialConvolution (List.ofFn (fun j : Fin (r + 2) =>
        ((G.toTree.cost j).1 : ℂ) + ((W : ℂ) / (L : ℂ)) *
          ((G.toTree.cost j).2 : ℂ))) (L : ℂ)
  rw [hprefactor, mul_one, hweight, hactions]
  have hclock : ((L * 1 : ℝ) : ℂ) = (L : ℂ) := by simp
  rw [hclock]

end Hilbert16.MixedLayers
