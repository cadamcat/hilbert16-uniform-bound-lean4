import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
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

private lemma mixedLeftSlopeCost_abs_le (S : MixedSpec) (μ : MixedFastIndex S) :
    |(mixedLeftCost S true μ : ℝ)| ≤
      (∑ j, |(S.left.slope j : ℝ)|) * (additiveFastDegree μ : ℝ) := by
  have hsplit : additiveFastDegree μ =
      (∑ j : Fin S.left.count, μ (Fin.castAdd S.right.count j)) +
        ∑ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) := by
    simp only [additiveFastDegree, Fin.sum_univ_add]
  have hleftDegree :
      (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) ≤
        (additiveFastDegree μ : ℝ) := by
    have hsplitR := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hsplitR
    rw [hsplitR]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
  have hcoord : ∀ j : Fin S.left.count,
      (μ (Fin.castAdd S.right.count j) : ℝ) ≤
        ∑ i : Fin S.left.count, (μ (Fin.castAdd S.right.count i) : ℝ) := by
    intro j
    exact Finset.single_le_sum (f := fun i : Fin S.left.count =>
      (μ (Fin.castAdd S.right.count i) : ℝ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
  have hcast : (mixedLeftCost S true μ : ℝ) =
      ∑ j : Fin S.left.count,
        (S.left.slope j : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ) := by
    rw [mixedLeftCost]
    push_cast
    rfl
  rw [hcast]
  calc
    _ ≤ ∑ j : Fin S.left.count,
        |(S.left.slope j : ℝ)| * (μ (Fin.castAdd S.right.count j) : ℝ) := by
      calc
        _ ≤ ∑ j : Fin S.left.count,
            |(S.left.slope j : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [abs_mul, abs_of_nonneg (show
            (0 : ℝ) ≤ (μ (Fin.castAdd S.right.count j) : ℝ) by positivity)]
    _ ≤ (∑ j : Fin S.left.count, |(S.left.slope j : ℝ)|) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
      calc
        _ ≤ ∑ j : Fin S.left.count,
            |(S.left.slope j : ℝ)| *
              (∑ i : Fin S.left.count, (μ (Fin.castAdd S.right.count i) : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
        _ = _ := by rw [Finset.sum_mul]
    _ ≤ (∑ j : Fin S.left.count, |(S.left.slope j : ℝ)|) *
        (additiveFastDegree μ : ℝ) :=
      mul_le_mul_of_nonneg_left hleftDegree
        (Finset.sum_nonneg fun j _ => abs_nonneg _)

private lemma mixedRightSlopeCost_abs_le (S : MixedSpec) (μ : MixedFastIndex S) :
    |(mixedRightCost S true μ : ℝ)| ≤
      (∑ j, |(S.right.slope j : ℝ)|) * (additiveFastDegree μ : ℝ) := by
  have hsplit : additiveFastDegree μ =
      (∑ j : Fin S.left.count, μ (Fin.castAdd S.right.count j)) +
        ∑ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) := by
    simp only [additiveFastDegree, Fin.sum_univ_add]
  have hrightDegree :
      (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) ≤
        (additiveFastDegree μ : ℝ) := by
    have hsplitR := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hsplitR
    rw [hsplitR]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
  have hcoord : ∀ j : Fin S.right.count,
      (μ (Fin.natAdd S.left.count j) : ℝ) ≤
        ∑ i : Fin S.right.count, (μ (Fin.natAdd S.left.count i) : ℝ) := by
    intro j
    exact Finset.single_le_sum (f := fun i : Fin S.right.count =>
      (μ (Fin.natAdd S.left.count i) : ℝ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
  have hcast : (mixedRightCost S true μ : ℝ) =
      ∑ j : Fin S.right.count,
        (S.right.slope j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ) := by
    rw [mixedRightCost]
    push_cast
    rfl
  rw [hcast]
  calc
    _ ≤ ∑ j : Fin S.right.count,
        |(S.right.slope j : ℝ)| * (μ (Fin.natAdd S.left.count j) : ℝ) := by
      calc
        _ ≤ ∑ j : Fin S.right.count,
            |(S.right.slope j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [abs_mul, abs_of_nonneg (show
            (0 : ℝ) ≤ (μ (Fin.natAdd S.left.count j) : ℝ) by positivity)]
    _ ≤ (∑ j : Fin S.right.count, |(S.right.slope j : ℝ)|) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
      calc
        _ ≤ ∑ j : Fin S.right.count,
            |(S.right.slope j : ℝ)| *
              (∑ i : Fin S.right.count, (μ (Fin.natAdd S.left.count i) : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
        _ = _ := by rw [Finset.sum_mul]
    _ ≤ (∑ j : Fin S.right.count, |(S.right.slope j : ℝ)|) *
        (additiveFastDegree μ : ℝ) :=
      mul_le_mul_of_nonneg_left hrightDegree
        (Finset.sum_nonneg fun j _ => abs_nonneg _)

/-- Source: `08-mixed.tex:306–325,349–358`.

Bound each absolute layer slope by the sum of absolute slopes in the finite two lists, then sum its index multiplicities. Every event has at least one fast coordinate, so eventCount <= total fast degree by single_le_sum and fast_event. hH bounds homogeneous count by eventCount+inputCount <= mass. Combine by triangle inequalities. Constants: the fixed displayed 1+sum abs slopes; no rate or field hypotheses; use hH as a premise so no pending lemma is needed for this proof. -/
theorem mixedSmall_cost_mass_slope (S : MixedSpec)
    (hH : ∀ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      T.homogeneousCost g ≤ (T.eventCount + T.inputCount : ℕ)) :
    ∀ (T : OrderedMixedTree S) g,
      |((T.cost g).2 : ℝ)| ≤ mixedMassSlopeConstant S * (T.mass : ℝ) := by
  intro T g
  let slopeTotal : ℝ :=
    (∑ j : Fin S.left.count, |(S.left.slope j : ℝ)|) +
      ∑ j : Fin S.right.count, |(S.right.slope j : ℝ)|
  let degreeMass : ℕ := ∑ p : Fin T.eventCount, additiveFastDegree (T.index p)
  let degreeMassR : ℝ := (degreeMass : ℝ)
  let inputMassR : ℝ := (T.inputCount : ℝ)
  have hslopeNonneg : 0 ≤ slopeTotal := by
    dsimp [slopeTotal]
    exact add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hleftCoeff : (∑ j : Fin S.left.count, |(S.left.slope j : ℝ)|) ≤ slopeTotal := by
    dsimp [slopeTotal]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hrightCoeff : (∑ j : Fin S.right.count, |(S.right.slope j : ℝ)|) ≤ slopeTotal := by
    dsimp [slopeTotal]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hleftMass : ∀ p : Fin T.eventCount,
      |(mixedLeftCost S true (T.index p) : ℝ)| ≤
        slopeTotal * (additiveFastDegree (T.index p) : ℝ) := by
    intro p
    calc
      |(mixedLeftCost S true (T.index p) : ℝ)| ≤
          (∑ j : Fin S.left.count, |(S.left.slope j : ℝ)|) *
            (additiveFastDegree (T.index p) : ℝ) := mixedLeftSlopeCost_abs_le S _
      _ ≤ slopeTotal * (additiveFastDegree (T.index p) : ℝ) :=
        mul_le_mul_of_nonneg_right hleftCoeff (Nat.cast_nonneg _)
  have hrightMass : ∀ p : Fin T.eventCount,
      |(mixedRightCost S true (T.index p) : ℝ)| ≤
        slopeTotal * (additiveFastDegree (T.index p) : ℝ) := by
    intro p
    calc
      |(mixedRightCost S true (T.index p) : ℝ)| ≤
          (∑ j : Fin S.right.count, |(S.right.slope j : ℝ)|) *
            (additiveFastDegree (T.index p) : ℝ) := mixedRightSlopeCost_abs_le S _
      _ ≤ slopeTotal * (additiveFastDegree (T.index p) : ℝ) :=
        mul_le_mul_of_nonneg_right hrightCoeff (Nat.cast_nonneg _)
  let layerCost : Fin T.eventCount → ℝ := fun p =>
    ((if g.val ≤ p.val then mixedLeftCost S true (T.index p)
      else mixedRightCost S true (T.index p) : ℚ) : ℝ)
  have hlayer : |∑ p : Fin T.eventCount, layerCost p| ≤ slopeTotal * degreeMassR := by
    calc
      |∑ p : Fin T.eventCount, layerCost p| ≤
          ∑ p : Fin T.eventCount, |layerCost p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin T.eventCount,
          slopeTotal * (additiveFastDegree (T.index p) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        dsimp [layerCost]
        split_ifs with h
        · exact hleftMass p
        · exact hrightMass p
      _ = slopeTotal * degreeMassR := by
        simp only [degreeMassR, degreeMass, Nat.cast_sum]
        rw [Finset.mul_sum]
  have hfastDegree : ∀ p : Fin T.eventCount, 1 ≤ additiveFastDegree (T.index p) := by
    intro p
    rcases T.fast_event p with hleft | hright
    · rcases hleft with ⟨j, hj, hpos⟩
      have hcoord : 1 ≤ T.index p (Fin.castAdd S.right.count j) := by omega
      have hsum : T.index p (Fin.castAdd S.right.count j) ≤ additiveFastDegree (T.index p) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := fun i : Fin (S.left.count + S.right.count) =>
          T.index p i) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    · rcases hright with ⟨j, hj, hpos⟩
      have hcoord : 1 ≤ T.index p (Fin.natAdd S.left.count j) := by omega
      have hsum : T.index p (Fin.natAdd S.left.count j) ≤ additiveFastDegree (T.index p) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := fun i : Fin (S.left.count + S.right.count) =>
          T.index p i) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
  have heventDegree : T.eventCount ≤ degreeMass := by
    dsimp [degreeMass]
    calc
      T.eventCount = ∑ p : Fin T.eventCount, (1 : ℕ) := by simp
      _ ≤ ∑ p : Fin T.eventCount, additiveFastDegree (T.index p) :=
        Finset.sum_le_sum fun p _ => hfastDegree p
  have hhomNonneg : 0 ≤ (T.homogeneousCost g : ℝ) := by
    have hhomNonnegQ : 0 ≤ T.homogeneousCost g := by
      unfold OrderedMixedTree.homogeneousCost
      apply add_nonneg
      · split_ifs <;> norm_num
      · apply Finset.sum_nonneg
        intro parent hparent
        apply List.sum_nonneg
        intro term hterm
        rcases List.mem_map.mp hterm with ⟨child, hchild, rfl⟩
        cases child with
        | none => dsimp; split_ifs <;> norm_num
        | some i => dsimp; split_ifs <;> norm_num
    exact_mod_cast hhomNonnegQ
  have hhomBound : (T.homogeneousCost g : ℝ) ≤ degreeMassR + inputMassR := by
    have hhomBound' : (T.homogeneousCost g : ℝ) ≤ (T.eventCount + T.inputCount : ℝ) := by
      exact_mod_cast hH T g
    have heventDegreeR : (T.eventCount : ℝ) ≤ degreeMassR := by
      dsimp [degreeMassR]
      exact_mod_cast heventDegree
    dsimp [degreeMassR, inputMassR] at hhomBound' heventDegreeR ⊢
    linarith
  have hhomTermCastBound :
      ((if S.damped then T.homogeneousCost g else 0 : ℚ) : ℝ) ≤
        degreeMassR + inputMassR := by
    by_cases hd : S.damped
    · simpa [hd] using hhomBound
    · simp [hd]
      positivity
  have hhomTermCastNonneg :
      0 ≤ ((if S.damped then T.homogeneousCost g else 0 : ℚ) : ℝ) := by
    by_cases hd : S.damped
    · simpa [hd] using hhomNonneg
    · simp [hd]
  have hcost : (T.cost g).2 =
      (∑ p : Fin T.eventCount, if g.val ≤ p.val then
        mixedLeftCost S true (T.index p) else mixedRightCost S true (T.index p)) +
        (if S.damped then T.homogeneousCost g else 0) := rfl
  have hcostReal : ((T.cost g).2 : ℝ) =
      (∑ p : Fin T.eventCount, layerCost p) +
        ((if S.damped then T.homogeneousCost g else 0 : ℚ) : ℝ) := by
    rw [hcost]
    push_cast
    simp [layerCost]
  have hsumBound : |((T.cost g).2 : ℝ)| ≤
      slopeTotal * degreeMassR + (degreeMassR + inputMassR) := by
    rw [hcostReal]
    calc
      _ ≤ |∑ p : Fin T.eventCount, layerCost p| +
          |((if S.damped then T.homogeneousCost g else 0 : ℚ) : ℝ)| := abs_add_le _ _
      _ ≤ slopeTotal * degreeMassR + (degreeMassR + inputMassR) := by
        apply add_le_add hlayer
        rw [abs_of_nonneg hhomTermCastNonneg]
        exact hhomTermCastBound
  have hmassReal : (T.mass : ℝ) = inputMassR + degreeMassR := by
    simp [OrderedMixedTree.mass, degreeMass, degreeMassR, inputMassR]
  calc
    |((T.cost g).2 : ℝ)| ≤ slopeTotal * degreeMassR + (degreeMassR + inputMassR) := hsumBound
    _ ≤ (1 + slopeTotal) * (degreeMassR + inputMassR) := by
      have hinput : 0 ≤ inputMassR := by dsimp [inputMassR]; positivity
      nlinarith [mul_nonneg hslopeNonneg hinput]
    _ = mixedMassSlopeConstant S * (T.mass : ℝ) := by
      rw [hmassReal]
      dsimp [slopeTotal]
      unfold mixedMassSlopeConstant
      ring

end Hilbert16.MixedLayers
