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

/-! # The common-denominator lattice of ordered mixed tree costs

Each layer rate is a rational affine function of the slope, and both the intercept and
the slope of every layer are rational. The product of the reduced denominators of all of
them clears the denominators of every rate. The two cost coordinates of an ordered mixed
tree are finite sums of rates against natural multiplicities, together with the integral
homogeneous count, so both coordinates are integer multiples of the reciprocal of that
product. -/

private lemma mixedRateDenominator_pos (S : MixedSpec) : 0 < mixedRateDenominator S := by
  unfold mixedRateDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ =>
      Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
    (Finset.prod_pos fun j _ =>
      Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)

private lemma den_dvd_rateProduct (R : MixedRateList) (j : Fin R.count) {q : ℚ}
    (hq : q = R.intercept j ∨ q = R.slope j) :
    q.den ∣ ∏ i, (R.intercept i).den * (R.slope i).den := by
  have hmem : (R.intercept j).den * (R.slope j).den ∣
      ∏ i, (R.intercept i).den * (R.slope i).den :=
    Finset.dvd_prod_of_mem (fun i => (R.intercept i).den * (R.slope i).den)
      (Finset.mem_univ j)
  obtain rfl | rfl := hq
  · exact (dvd_mul_right _ _).trans hmem
  · exact (dvd_mul_left _ _).trans hmem

private lemma den_dvd_mixedRateDenominator_left (S : MixedSpec) (j : Fin S.left.count)
    {q : ℚ} (hq : q = S.left.intercept j ∨ q = S.left.slope j) :
    q.den ∣ mixedRateDenominator S := by
  have h := den_dvd_rateProduct S.left j hq
  have hB : (∏ i, (S.left.intercept i).den * (S.left.slope i).den) ∣
      (∏ i, (S.left.intercept i).den * (S.left.slope i).den) *
        ∏ i, (S.right.intercept i).den * (S.right.slope i).den := dvd_mul_right _ _
  simpa [mixedRateDenominator] using h.trans hB

private lemma den_dvd_mixedRateDenominator_right (S : MixedSpec) (j : Fin S.right.count)
    {q : ℚ} (hq : q = S.right.intercept j ∨ q = S.right.slope j) :
    q.den ∣ mixedRateDenominator S := by
  have h := den_dvd_rateProduct S.right j hq
  have hB : (∏ i, (S.right.intercept i).den * (S.right.slope i).den) ∣
      (∏ i, (S.left.intercept i).den * (S.left.slope i).den) *
        ∏ i, (S.right.intercept i).den * (S.right.slope i).den := dvd_mul_left _ _
  simpa [mixedRateDenominator] using h.trans hB

/-- A finite sum of rationals whose products with `N` are integral is again integral
after multiplication by `N`. -/
private theorem exists_int_mul_rate_sum {n : ℕ} (q : Fin n → ℚ) (m : Fin n → ℕ) (N : ℕ)
    (hden : ∀ j, (q j).den ∣ N) :
    ∃ z : ℤ, (N : ℚ) * ∑ j, q j * (m j : ℚ) = (z : ℚ) := by
  classical
  choose k hk using hden
  refine ⟨∑ j, (q j).num * k j * (m j : ℤ), ?_⟩
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hkq : ((q j).den : ℚ) * (k j : ℚ) = (N : ℚ) := by
    exact_mod_cast (hk j).symm
  calc (N : ℚ) * (q j * (m j : ℚ))
      = (q j * (q j).den) * (k j : ℚ) * (m j : ℚ) := by
        rw [← hkq]
        ring
    _ = (((q j).num * k j * (m j : ℤ) : ℤ) : ℚ) := by
        push_cast
        rw [Rat.mul_den_eq_num]

private lemma exists_int_mul_finset_sum {ι : Type*} (D : ℚ) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, D * f i = (z : ℚ)) :
    ∃ z : ℤ, D * s.sum f = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨za, hza⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨zs, hzs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      refine ⟨za + zs, ?_⟩
      rw [Finset.sum_insert ha, mul_add, hza, hzs, Int.cast_add]

private lemma exists_int_mul_list_sum {N : ℕ} {l : List ℚ}
    (h : ∀ x ∈ l, ∃ z : ℤ, (N : ℚ) * x = (z : ℚ)) :
    ∃ z : ℤ, (N : ℚ) * l.sum = (z : ℚ) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
      obtain ⟨za, hza⟩ := h a (by simp)
      obtain ⟨zt, hzt⟩ := ih fun x hx => h x (by simp [hx])
      refine ⟨za + zt, ?_⟩
      rw [List.sum_cons, mul_add, hza, hzt, Int.cast_add]

private lemma mixedLeftCost_false_mul (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * mixedLeftCost S false μ = (z : ℚ) := by
  obtain ⟨z, hz⟩ := exists_int_mul_rate_sum (fun j : Fin S.left.count => S.left.intercept j)
    (fun j => μ (Fin.castAdd S.right.count j)) (mixedRateDenominator S)
    (fun j => den_dvd_mixedRateDenominator_left S j (Or.inl rfl))
  exact ⟨z, by simpa [mixedLeftCost] using hz⟩

private lemma mixedLeftCost_true_mul (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * mixedLeftCost S true μ = (z : ℚ) := by
  obtain ⟨z, hz⟩ := exists_int_mul_rate_sum (fun j : Fin S.left.count => S.left.slope j)
    (fun j => μ (Fin.castAdd S.right.count j)) (mixedRateDenominator S)
    (fun j => den_dvd_mixedRateDenominator_left S j (Or.inr rfl))
  exact ⟨z, by simpa [mixedLeftCost] using hz⟩

private lemma mixedRightCost_false_mul (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * mixedRightCost S false μ = (z : ℚ) := by
  obtain ⟨z, hz⟩ := exists_int_mul_rate_sum (fun j : Fin S.right.count => S.right.intercept j)
    (fun j => μ (Fin.natAdd S.left.count j)) (mixedRateDenominator S)
    (fun j => den_dvd_mixedRateDenominator_right S j (Or.inl rfl))
  exact ⟨z, by simpa [mixedRightCost] using hz⟩

private lemma mixedRightCost_true_mul (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * mixedRightCost S true μ = (z : ℚ) := by
  obtain ⟨z, hz⟩ := exists_int_mul_rate_sum (fun j : Fin S.right.count => S.right.slope j)
    (fun j => μ (Fin.natAdd S.left.count j)) (mixedRateDenominator S)
    (fun j => den_dvd_mixedRateDenominator_right S j (Or.inr rfl))
  exact ⟨z, by simpa [mixedRightCost] using hz⟩

/-- A natural number times an indicator is integral. -/
private lemma int_mul_ite_one (N : ℕ) (c : Prop) [Decidable c] :
    ∃ z : ℤ, (N : ℚ) * (if c then (1 : ℚ) else 0) = (z : ℚ) := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact ⟨(N : ℤ), by push_cast; ring⟩
  · rw [ite_eq_right hc]
    exact ⟨0, by simp⟩

/-- The homogeneous count is a sum of indicators, hence integral. -/
private lemma homogeneousCost_mul (S : MixedSpec) (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * T.homogeneousCost g = (z : ℚ) := by
  classical
  have hbody : ∀ parent ∈ (Finset.univ : Finset (Fin T.eventCount)),
      ∃ z : ℤ, (mixedRateDenominator S : ℚ) *
        ((T.children parent).map (fun child => match child with
          | none => if g.val ≤ parent.val then (1 : ℚ) else 0
          | some i => if i.val < g.val ∧ g.val ≤ parent.val then 1 else 0)).sum = (z : ℚ) := by
    intro parent _
    apply exists_int_mul_list_sum
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨child, _, rfl⟩ := hx
    cases child with
    | none =>
        dsimp only
        exact int_mul_ite_one (mixedRateDenominator S) (g.val ≤ parent.val)
    | some i =>
        dsimp only
        exact int_mul_ite_one (mixedRateDenominator S) (i.val < g.val ∧ g.val ≤ parent.val)
  obtain ⟨z1, hz1⟩ := int_mul_ite_one (mixedRateDenominator S) (g.val = T.eventCount)
  obtain ⟨z2, hz2⟩ := exists_int_mul_finset_sum (mixedRateDenominator S : ℚ)
    (Finset.univ : Finset (Fin T.eventCount))
    (fun parent => ((T.children parent).map (fun child => match child with
      | none => if g.val ≤ parent.val then (1 : ℚ) else 0
      | some i => if i.val < g.val ∧ g.val ≤ parent.val then 1 else 0)).sum) hbody
  refine ⟨z1 + z2, ?_⟩
  rw [OrderedMixedTree.homogeneousCost, mul_add, hz1, Int.cast_add]
  exact congrArg (fun t : ℚ => (z1 : ℚ) + t) hz2

private lemma cost_fst_mul (S : MixedSpec) (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * (T.cost g).1 = (z : ℚ) := by
  classical
  have hterm : ∀ parent ∈ (Finset.univ : Finset (Fin T.eventCount)),
      ∃ z : ℤ, (mixedRateDenominator S : ℚ) *
        (if g.val ≤ parent.val then mixedLeftCost S false (T.index parent)
          else mixedRightCost S false (T.index parent)) = (z : ℚ) := by
    intro parent _
    by_cases h : g.val ≤ parent.val
    · rw [ite_eq_left h]
      exact mixedLeftCost_false_mul S (T.index parent)
    · rw [ite_eq_right h]
      exact mixedRightCost_false_mul S (T.index parent)
  obtain ⟨z, hz⟩ := exists_int_mul_finset_sum (mixedRateDenominator S : ℚ)
    (Finset.univ : Finset (Fin T.eventCount))
    (fun parent => if g.val ≤ parent.val then mixedLeftCost S false (T.index parent)
      else mixedRightCost S false (T.index parent)) hterm
  exact ⟨z, by simpa [OrderedMixedTree.cost] using hz⟩

private lemma cost_snd_mul (S : MixedSpec) (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * (T.cost g).2 = (z : ℚ) := by
  classical
  have hterm : ∀ parent ∈ (Finset.univ : Finset (Fin T.eventCount)),
      ∃ z : ℤ, (mixedRateDenominator S : ℚ) *
        (if g.val ≤ parent.val then mixedLeftCost S true (T.index parent)
          else mixedRightCost S true (T.index parent)) = (z : ℚ) := by
    intro parent _
    by_cases h : g.val ≤ parent.val
    · rw [ite_eq_left h]
      exact mixedLeftCost_true_mul S (T.index parent)
    · rw [ite_eq_right h]
      exact mixedRightCost_true_mul S (T.index parent)
  obtain ⟨z1, hz1⟩ := exists_int_mul_finset_sum (mixedRateDenominator S : ℚ)
    (Finset.univ : Finset (Fin T.eventCount))
    (fun parent => if g.val ≤ parent.val then mixedLeftCost S true (T.index parent)
      else mixedRightCost S true (T.index parent)) hterm
  have hhom : ∃ z : ℤ, (mixedRateDenominator S : ℚ) *
      (if S.damped then T.homogeneousCost g else 0) = (z : ℚ) := by
    by_cases h : S.damped
    · rw [ite_eq_left h]
      exact homogeneousCost_mul S T g
    · rw [ite_eq_right h]
      exact ⟨0, by simp⟩
  obtain ⟨z2, hz2⟩ := hhom
  refine ⟨z1 + z2, ?_⟩
  have hsplit : (T.cost g).2 =
      (∑ parent, if g.val ≤ parent.val then mixedLeftCost S true (T.index parent)
        else mixedRightCost S true (T.index parent)) +
      (if S.damped then T.homogeneousCost g else 0) := by
    simp [OrderedMixedTree.cost]
  rw [hsplit, mul_add, hz1, hz2, Int.cast_add]

/-- Source: `08-mixed.tex:349–358,536–553`.

The displayed denominator is a product of positive rational denominators. Each rate multiplied by it is integral; integral multiples, finite sums and the integral homogeneous count remain integral. Unfold the two cost coordinates and use those closure properties. No tree induction or rate positivity is needed. Constants: one fixed positive natural denominator for the two finite rate lists; all divisions occur in Q, never in N. -/
theorem mixedTree_cost_common_denominator (S : MixedSpec) :
    0 < mixedRateDenominator S ∧ ∀ (T : OrderedMixedTree S) g,
      (∃ z : ℤ, (T.cost g).1 = (z : ℚ) / (mixedRateDenominator S : ℚ)) ∧
      (∃ z : ℤ, (T.cost g).2 = (z : ℚ) / (mixedRateDenominator S : ℚ)) := by
  refine ⟨mixedRateDenominator_pos S, ?_⟩
  intro T g
  have hD : (mixedRateDenominator S : ℚ) ≠ 0 := by
    exact_mod_cast (mixedRateDenominator_pos S).ne'
  constructor
  · obtain ⟨z, hz⟩ := cost_fst_mul S T g
    exact ⟨z, (eq_div_iff hD).mpr (by rw [mul_comm]; exact hz)⟩
  · obtain ⟨z, hz⟩ := cost_snd_mul S T g
    exact ⟨z, (eq_div_iff hD).mpr (by rw [mul_comm]; exact hz)⟩

end Hilbert16.MixedLayers
