import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.TreeSomeCount
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private theorem homogeneousList_sum_nonneg {r : ℕ} (f : Option (Fin r) → ℚ)
    (hf : ∀ x, 0 ≤ f x) : ∀ L : List (Option (Fin r)), 0 ≤ (L.map f).sum
  | [] => by simp
  | x :: L => by
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hf x) (homogeneousList_sum_nonneg f hf L)

private theorem homogeneousList_sum_le_counts {r : ℕ} (f : Option (Fin r) → ℚ)
    (hf : ∀ x, f x ≤ 1) : ∀ L : List (Option (Fin r)),
      (L.map f).sum ≤ (L.count none : ℚ) + ∑ i : Fin r, (L.count (some i) : ℚ)
  | [] => by simp
  | none :: L => by
      have ih := homogeneousList_sum_le_counts f hf L
      simp only [List.map_cons, List.sum_cons, List.count_cons_self, Nat.cast_add,
        Nat.cast_one]
      have hsome : ∑ i : Fin r, ((none :: L).count (some i) : ℚ) =
          ∑ i : Fin r, (L.count (some i) : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hsome]
      linarith [hf none]
  | some i₀ :: L => by
      have ih := homogeneousList_sum_le_counts f hf L
      simp only [List.map_cons, List.sum_cons]
      have hnone : (some i₀ :: L).count none = L.count none := by simp
      have hsome : ∑ i : Fin r, ((some i₀ :: L).count (some i) : ℚ) =
          (∑ i : Fin r, (L.count (some i) : ℚ)) + 1 := by
        have hterm : ∀ i : Fin r,
            ((some i₀ :: L).count (some i) : ℚ) =
              (L.count (some i) : ℚ) + if i = i₀ then 1 else 0 := by
          intro i
          rw [List.count_cons]
          simp only [beq_iff_eq, Option.some.injEq]
          by_cases h : i = i₀
          · subst h
            simp
          · simp [h, Ne.symm h]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hnone, hsome]
      linarith [hf (some i₀)]

/-- Source: `08-mixed.tex:306–337`.

Each crossing indicator is zero or one. Bound none entries by their full count and some entries by the total nonroot-event count, then add the root indicator <=1. Use OrderedMixedTree.sum_count_some and event_positive. Nonnegativity is termwise. Constants: total internal edges=eventCount-1 and input leaves=inputCount; RHS casts the natural sum into Q. -/
theorem mixedTree_homogeneousCost_bound {S : MixedSpec} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    0 ≤ T.homogeneousCost g ∧ T.homogeneousCost g ≤ (T.eventCount + T.inputCount : ℕ) := by
  let crossing : Fin T.eventCount → Option (Fin T.eventCount) → ℚ := fun parent child =>
    match child with
    | none => if g.val ≤ parent.val then 1 else 0
    | some i => if i.val < g.val ∧ g.val ≤ parent.val then 1 else 0
  have hcross_nonneg (parent : Fin T.eventCount) (child : Option (Fin T.eventCount)) :
      0 ≤ crossing parent child := by
    cases child <;> simp [crossing] <;> split_ifs <;> norm_num
  have hcross_le_one (parent : Fin T.eventCount) (child : Option (Fin T.eventCount)) :
      crossing parent child ≤ 1 := by
    cases child <;> simp [crossing] <;> split_ifs <;> norm_num
  have hnone :
      (∑ parent : Fin T.eventCount, ((T.children parent).count none : ℚ)) =
        (T.inputCount : ℚ) := by
    unfold OrderedMixedTree.inputCount
    push_cast
    rfl
  have hsome :
      (∑ parent : Fin T.eventCount, ∑ c : Fin T.eventCount,
        ((T.children parent).count (some c) : ℚ)) =
          ((T.eventCount - 1 : ℕ) : ℚ) := by
    exact_mod_cast OrderedMixedTree.sum_count_some T
  have hchildren_nonneg :
      0 ≤ ∑ parent : Fin T.eventCount, ((T.children parent).map (crossing parent)).sum :=
    Finset.sum_nonneg fun parent _ =>
      homogeneousList_sum_nonneg (crossing parent) (hcross_nonneg parent) (T.children parent)
  have hchildren_bound :
      (∑ parent : Fin T.eventCount, ((T.children parent).map (crossing parent)).sum) ≤
        (T.inputCount : ℚ) + ((T.eventCount - 1 : ℕ) : ℚ) := by
    calc
      _ ≤ ∑ parent : Fin T.eventCount,
          (((T.children parent).count none : ℚ) +
            ∑ c : Fin T.eventCount, ((T.children parent).count (some c) : ℚ)) :=
        Finset.sum_le_sum fun parent _ =>
          homogeneousList_sum_le_counts (crossing parent) (hcross_le_one parent)
            (T.children parent)
      _ = (∑ parent : Fin T.eventCount, ((T.children parent).count none : ℚ)) +
          ∑ parent : Fin T.eventCount, ∑ c : Fin T.eventCount,
            ((T.children parent).count (some c) : ℚ) := by
        rw [Finset.sum_add_distrib]
      _ = (T.inputCount : ℚ) + ((T.eventCount - 1 : ℕ) : ℚ) := by rw [hnone, hsome]
  constructor
  · change 0 ≤ (if g.val = T.eventCount then (1 : ℚ) else 0) +
        ∑ parent : Fin T.eventCount, ((T.children parent).map (crossing parent)).sum
    have hroot : 0 ≤ if g.val = T.eventCount then (1 : ℚ) else 0 := by
      split_ifs <;> norm_num
    exact add_nonneg hroot hchildren_nonneg
  · change (if g.val = T.eventCount then (1 : ℚ) else 0) +
        ∑ parent : Fin T.eventCount, ((T.children parent).map (crossing parent)).sum ≤
          ((T.eventCount + T.inputCount : ℕ) : ℚ)
    have hroot : (if g.val = T.eventCount then (1 : ℚ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hevent : 1 ≤ T.eventCount := Nat.succ_le_of_lt T.event_positive
    have hsub : ((T.eventCount - 1 : ℕ) : ℚ) + 1 = (T.eventCount : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hevent
    calc
      _ ≤ 1 + ((T.inputCount : ℚ) + ((T.eventCount - 1 : ℕ) : ℚ)) :=
        add_le_add hroot hchildren_bound
      _ = ((T.eventCount + T.inputCount : ℕ) : ℚ) := by
        push_cast
        linarith

end Hilbert16.MixedLayers
