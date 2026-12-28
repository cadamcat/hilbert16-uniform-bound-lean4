import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private lemma mixedSmall_finite_sum_slope_bound {α : Type*} [Fintype α]
    [DecidableEq α] (C : ℝ) (a b : α → ℝ)
    (h : ∀ x, -(C * a x) ≤ b x) :
    -(C * ∑ x, a x) ≤ ∑ x, b x := by
  calc
    -(C * ∑ x, a x) = ∑ x, -(C * a x) := by
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
    _ ≤ ∑ x, b x := Finset.sum_le_sum fun x _ => h x

private lemma mixedSmall_left_generator_slope_bound {S : MixedSpec}
    (R : MixedSmallRateData S) (j : Fin S.left.count) :
    -(mixedNegativeSlopeConstant S * (S.left.intercept j : ℝ)) ≤
      (S.left.slope j : ℝ) := by
  by_cases hp : 0 < (S.left.intercept j : ℝ)
  · have hratioK :
        max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) ≤
          mixedNegativeSlopeConstant S := by
      let f : Fin S.left.count → ℝ := fun i =>
        if 0 < (S.left.intercept i : ℝ) then
          max 0 (-(S.left.slope i : ℝ) / (S.left.intercept i : ℝ)) else 0
      have hsingle : f j ≤ ∑ i : Fin S.left.count, f i := by
        exact Finset.single_le_sum (f := f)
          (fun i _ => by dsimp [f]; split_ifs <;> positivity) (Finset.mem_univ j)
      have hsumCast : (∑ i : Fin S.left.count, f i) =
          ∑ i : Fin S.left.count,
            if 0 < S.left.intercept i then
              max 0 (-(S.left.slope i : ℝ) / (S.left.intercept i : ℝ)) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hpos : 0 < (S.left.intercept i : ℝ) ↔ 0 < S.left.intercept i := Rat.cast_pos
        dsimp [f]
        by_cases h : 0 < (S.left.intercept i : ℝ)
        · have hq := hpos.mp h
          simp [h, hq]
        · have hq : ¬ 0 < S.left.intercept i := fun hq => h (hpos.mpr hq)
          simp [h, hq]
      have hright : 0 ≤ ∑ i : Fin S.right.count,
          if 0 < S.right.intercept i then
            max 0 (-(S.right.slope i : ℝ) / (S.right.intercept i : ℝ)) else 0 := by
        apply Finset.sum_nonneg
        intro i hi
        split_ifs <;> positivity
      have hp' : f j = max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) := by
        dsimp [f]
        simp [hp]
      have hselected : max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) ≤
          ∑ i : Fin S.left.count,
            if 0 < S.left.intercept i then
              max 0 (-(S.left.slope i : ℝ) / (S.left.intercept i : ℝ)) else 0 := by
        calc
          _ = f j := hp'.symm
          _ ≤ ∑ i : Fin S.left.count, f i := hsingle
          _ = _ := hsumCast
      unfold mixedNegativeSlopeConstant
      exact le_trans hselected
        (le_trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
          (le_add_of_nonneg_right hright))
    have hdiv : -(S.left.slope j : ℝ) / (S.left.intercept j : ℝ) ≤
        max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) := le_max_right _ _
    have hmul : (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) *
          (S.left.intercept j : ℝ) ≤
        mixedNegativeSlopeConstant S * (S.left.intercept j : ℝ) := by
      exact le_trans
        (mul_le_mul_of_nonneg_right hdiv (le_of_lt hp))
        (mul_le_mul_of_nonneg_right hratioK (le_of_lt hp))
    have hcancel : (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) *
        (S.left.intercept j : ℝ) = -(S.left.slope j : ℝ) := by
      field_simp
    rw [hcancel] at hmul
    linarith
  · have hzero : (S.left.intercept j : ℝ) = 0 := le_antisymm (le_of_not_gt hp)
      (R.left_nonnegative j)
    have hzeroQ : S.left.intercept j = 0 := by exact_mod_cast hzero
    have hslope : 0 < (S.left.slope j : ℝ) := by
      exact_mod_cast R.left_zero_slope j hzeroQ
    change -(mixedNegativeSlopeConstant S * (S.left.intercept j : ℝ)) ≤
      (S.left.slope j : ℝ)
    rw [hzero]
    simp only [mul_zero, neg_zero]
    exact hslope.le

private lemma mixedSmall_right_generator_slope_bound {S : MixedSpec}
    (R : MixedSmallRateData S) (j : Fin S.right.count) :
    -(mixedNegativeSlopeConstant S * (S.right.intercept j : ℝ)) ≤
      (S.right.slope j : ℝ) := by
  by_cases hp : 0 < (S.right.intercept j : ℝ)
  · have hratioK :
        max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) ≤
          mixedNegativeSlopeConstant S := by
      let f : Fin S.right.count → ℝ := fun i =>
        if 0 < (S.right.intercept i : ℝ) then
          max 0 (-(S.right.slope i : ℝ) / (S.right.intercept i : ℝ)) else 0
      have hsingle : f j ≤ ∑ i : Fin S.right.count, f i := by
        exact Finset.single_le_sum (f := f)
          (fun i _ => by dsimp [f]; split_ifs <;> positivity) (Finset.mem_univ j)
      have hsumCast : (∑ i : Fin S.right.count, f i) =
          ∑ i : Fin S.right.count,
            if 0 < S.right.intercept i then
              max 0 (-(S.right.slope i : ℝ) / (S.right.intercept i : ℝ)) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hpos : 0 < (S.right.intercept i : ℝ) ↔ 0 < S.right.intercept i := Rat.cast_pos
        dsimp [f]
        by_cases h : 0 < (S.right.intercept i : ℝ)
        · have hq := hpos.mp h
          simp [h, hq]
        · have hq : ¬ 0 < S.right.intercept i := fun hq => h (hpos.mpr hq)
          simp [h, hq]
      have hleft : 0 ≤ ∑ i : Fin S.left.count,
          if 0 < S.left.intercept i then
            max 0 (-(S.left.slope i : ℝ) / (S.left.intercept i : ℝ)) else 0 := by
        apply Finset.sum_nonneg
        intro i hi
        split_ifs <;> positivity
      have hp' : f j = max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) := by
        dsimp [f]
        simp [hp]
      have hselected : max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) ≤
          ∑ i : Fin S.right.count,
            if 0 < S.right.intercept i then
              max 0 (-(S.right.slope i : ℝ) / (S.right.intercept i : ℝ)) else 0 := by
        calc
          _ = f j := hp'.symm
          _ ≤ ∑ i : Fin S.right.count, f i := hsingle
          _ = _ := hsumCast
      unfold mixedNegativeSlopeConstant
      exact le_trans hselected
        (le_add_of_nonneg_left
          (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hleft))
    have hdiv : -(S.right.slope j : ℝ) / (S.right.intercept j : ℝ) ≤
        max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) := le_max_right _ _
    have hmul : (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) *
          (S.right.intercept j : ℝ) ≤
        mixedNegativeSlopeConstant S * (S.right.intercept j : ℝ) := by
      exact le_trans
        (mul_le_mul_of_nonneg_right hdiv (le_of_lt hp))
        (mul_le_mul_of_nonneg_right hratioK (le_of_lt hp))
    have hcancel : (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) *
        (S.right.intercept j : ℝ) = -(S.right.slope j : ℝ) := by
      field_simp
    rw [hcancel] at hmul
    linarith
  · have hzero : (S.right.intercept j : ℝ) = 0 := le_antisymm (le_of_not_gt hp)
      (R.right_nonnegative j)
    have hzeroQ : S.right.intercept j = 0 := by exact_mod_cast hzero
    have hslope : 0 < (S.right.slope j : ℝ) := by
      exact_mod_cast R.right_zero_slope j hzeroQ
    change -(mixedNegativeSlopeConstant S * (S.right.intercept j : ℝ)) ≤
      (S.right.slope j : ℝ)
    rw [hzero]
    simp only [mul_zero, neg_zero]
    exact hslope.le

private lemma mixedSmall_left_cost_slope_bound {S : MixedSpec}
    (R : MixedSmallRateData S) (μ : MixedFastIndex S) :
    -(mixedNegativeSlopeConstant S * ((mixedLeftCost S false μ : ℚ) : ℝ)) ≤
      ((mixedLeftCost S true μ : ℚ) : ℝ) := by
  have hgen : ∀ j : Fin S.left.count,
      -(mixedNegativeSlopeConstant S *
        (((S.left.intercept j : ℚ) : ℝ) *
          ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ))) ≤
        (S.left.slope j : ℝ) * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
    intro j
    have hj := mul_le_mul_of_nonneg_right (mixedSmall_left_generator_slope_bound R j)
      (Nat.cast_nonneg (μ (Fin.castAdd S.right.count j)))
    calc
      _ = (-(mixedNegativeSlopeConstant S * (S.left.intercept j : ℝ))) *
            ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by ring
      _ ≤ _ := hj
  have hsum := mixedSmall_finite_sum_slope_bound (mixedNegativeSlopeConstant S)
    (fun j : Fin S.left.count =>
      (S.left.intercept j : ℝ) * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ))
    (fun j : Fin S.left.count =>
      (S.left.slope j : ℝ) * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ)) hgen
  simpa [mixedLeftCost, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using hsum

private lemma mixedSmall_right_cost_slope_bound {S : MixedSpec}
    (R : MixedSmallRateData S) (μ : MixedFastIndex S) :
    -(mixedNegativeSlopeConstant S * ((mixedRightCost S false μ : ℚ) : ℝ)) ≤
      ((mixedRightCost S true μ : ℚ) : ℝ) := by
  have hgen : ∀ j : Fin S.right.count,
      -(mixedNegativeSlopeConstant S *
        (((S.right.intercept j : ℚ) : ℝ) *
          ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ))) ≤
        (S.right.slope j : ℝ) * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
    intro j
    have hj := mul_le_mul_of_nonneg_right (mixedSmall_right_generator_slope_bound R j)
      (Nat.cast_nonneg (μ (Fin.natAdd S.left.count j)))
    calc
      _ = (-(mixedNegativeSlopeConstant S * (S.right.intercept j : ℝ))) *
            ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by ring
      _ ≤ _ := hj
  have hsum := mixedSmall_finite_sum_slope_bound (mixedNegativeSlopeConstant S)
    (fun j : Fin S.right.count =>
      (S.right.intercept j : ℝ) * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ))
    (fun j : Fin S.right.count =>
      (S.right.slope j : ℝ) * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ)) hgen
  simpa [mixedRightCost, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using hsum

private lemma mixedSmall_homogeneous_cost_nonneg {S : MixedSpec}
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    0 ≤ T.homogeneousCost g := by
  unfold OrderedMixedTree.homogeneousCost
  apply add_nonneg
  · split_ifs <;> norm_num
  · apply Finset.sum_nonneg
    intro parent hp
    apply List.sum_nonneg
    intro child hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    cases x with
    | none => simp only; exact ite_nonneg (by norm_num) (by norm_num)
    | some i => simp only; exact ite_nonneg (by norm_num) (by norm_num)

/-- Source: `08-mixed.tex:349–358,544–548`.

For a positive-intercept generator, the max(0,-slope/intercept) summand pays its negative slope. For a zero-intercept generator, R gives positive slope. Sum with the nonnegative index multiplicities on the same side of each gap. Homogeneous propagation adds nonnegative slope and zero intercept. Constants: fixed displayed 1+sum negative-slope/intercept ratios; zero denominators occur only in the unused if branch. -/
theorem mixedSmall_cost_negative_slope {S : MixedSpec} (R : MixedSmallRateData S) :
    ∀ (T : OrderedMixedTree S) g,
      -(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) ≤ ((T.cost g).2 : ℝ) := by
  intro T g
  let C := mixedNegativeSlopeConstant S
  have hcostA : ((T.cost g).1 : ℝ) =
      ∑ e : Fin T.eventCount,
        if g.val ≤ e.val then ((mixedLeftCost S false (T.index e) : ℚ) : ℝ)
        else ((mixedRightCost S false (T.index e) : ℚ) : ℝ) := by
    change ((∑ e : Fin T.eventCount,
      if g.val ≤ e.val then mixedLeftCost S false (T.index e)
      else mixedRightCost S false (T.index e) : ℚ) : ℝ) = _
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs <;> rfl
  have hcostB : ((T.cost g).2 : ℝ) =
      (∑ e : Fin T.eventCount,
        if g.val ≤ e.val then ((mixedLeftCost S true (T.index e) : ℚ) : ℝ)
        else ((mixedRightCost S true (T.index e) : ℚ) : ℝ)) +
        (if S.damped then (T.homogeneousCost g : ℝ) else 0) := by
    change (((∑ e : Fin T.eventCount,
      if g.val ≤ e.val then mixedLeftCost S true (T.index e)
      else mixedRightCost S true (T.index e) : ℚ) +
      (if S.damped then T.homogeneousCost g else 0) : ℚ) : ℝ) = _
    rw [Rat.cast_add, Rat.cast_sum]
    apply congrArg₂ (fun x y : ℝ => x + y)
    · apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> rfl
    · by_cases hd : S.damped = true <;> simp [hd]
  have hEvent : ∀ e : Fin T.eventCount,
      -(C * (if g.val ≤ e.val then
          ((mixedLeftCost S false (T.index e) : ℚ) : ℝ)
        else ((mixedRightCost S false (T.index e) : ℚ) : ℝ))) ≤
        (if g.val ≤ e.val then
          ((mixedLeftCost S true (T.index e) : ℚ) : ℝ)
        else ((mixedRightCost S true (T.index e) : ℚ) : ℝ)) := by
    intro e
    by_cases h : g.val ≤ e.val
    · simpa [C, h] using mixedSmall_left_cost_slope_bound R (T.index e)
    · simpa [C, h] using mixedSmall_right_cost_slope_bound R (T.index e)
  have hLayers := mixedSmall_finite_sum_slope_bound C
    (fun e : Fin T.eventCount =>
      if g.val ≤ e.val then ((mixedLeftCost S false (T.index e) : ℚ) : ℝ)
      else ((mixedRightCost S false (T.index e) : ℚ) : ℝ))
    (fun e : Fin T.eventCount =>
      if g.val ≤ e.val then ((mixedLeftCost S true (T.index e) : ℚ) : ℝ)
      else ((mixedRightCost S true (T.index e) : ℚ) : ℝ)) hEvent
  change -(C * ((T.cost g).1 : ℝ)) ≤ ((T.cost g).2 : ℝ)
  rw [hcostA, hcostB]
  by_cases hd : S.damped = true
  · simp [hd]
    exact le_trans hLayers (le_add_of_nonneg_right
      (show 0 ≤ (T.homogeneousCost g : ℝ) by exact_mod_cast mixedSmall_homogeneous_cost_nonneg T g))
  · simpa [hd] using hLayers

end Hilbert16.MixedLayers
