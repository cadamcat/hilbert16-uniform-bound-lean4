import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.CoefficientSums
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ContourExpansion
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Support
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Uniform finite slope sums for a charge cluster -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def treeSlopeSeries {S : MixedSpec} (T : OrderedMixedTree S) (c₀ ν : ℝ)
    (B : ℚ) (l : ℕ) (L H : ℂ) : ℂ :=
  Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) * L ^ l *
    ∑' e : ℤ, mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e

def chargeSlopeSeries {S : MixedSpec} (c₀ ν : ℝ) (B : ℚ) (l : ℕ)
    (x : MixedCoefficientPoint S) (L H : ℂ) : ℂ :=
  Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) * L ^ l *
    ∑' e : ℤ, mixedTreeSeparatedSum c₀ ν B l e x * (H / L) ^ e

theorem exists_uniform_charge_support {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    ∃ Bs : Finset ℚ,
      (∀ (T : OrderedMixedTree S) B, (mixedSlopeGroup T.cost c₀ ν B).Nonempty → B ∈ Bs) ∧
      (∀ T : OrderedMixedTree S,
        (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / S.fastLower⌋₊ + 1) ∧
      (∀ (T : OrderedMixedTree S) B l e,
        mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 →
          B ∈ Bs ∧ l < ⌊2 * ν / S.fastLower⌋₊ + 1) := by
  classical
  let Bs := (slope_support_finite hc₀ hrates ν).toFinset
  have hBs : ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost c₀ ν B).Nonempty → B ∈ Bs := by
    intro T B hB
    rw [show Bs = _ from rfl, Set.Finite.mem_toFinset]
    exact ⟨T, hB⟩
  have hcard (T : OrderedMixedTree S) :
      (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / S.fastLower⌋₊ + 1 :=
    mixedCollisionCluster_card_le S.fastLower_positive T
      (fun j j' => mixedMainCost_pair_lower hrates hfast hc₀.le T j j')
  refine ⟨Bs, hBs, hcard, ?_⟩
  intro T B l e hne
  have hB : (mixedSlopeGroup T.cost c₀ ν B).Nonempty := by
    by_contra h
    exact hne (coefficient_eq_zero_of_slopeGroup_empty T.cost c₀ ν B l e h)
  have hl : l < (mixedSlopeGroup T.cost c₀ ν B).card := by
    by_contra h
    exact hne (coefficient_eq_zero_of_card_le T.cost c₀ ν B l e (le_of_not_gt h))
  exact ⟨hBs T B hB,
    hl.trans_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans (hcard T))⟩

theorem treeSlopeSeries_zero_of_card_le {S : MixedSpec} (T : OrderedMixedTree S)
    (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (L H : ℂ)
    (hl : (mixedSlopeGroup T.cost c₀ ν B).card ≤ l) :
    treeSlopeSeries T c₀ ν B l L H = 0 := by
  simp only [treeSlopeSeries, coefficient_eq_zero_of_card_le T.cost c₀ ν B l _ hl,
    zero_mul, tsum_zero, mul_zero]

theorem treeSlopeSeries_zero_of_not_slope {S : MixedSpec} (T : OrderedMixedTree S)
    (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (L H : ℂ)
    (hB : ¬(mixedSlopeGroup T.cost c₀ ν B).Nonempty) :
    treeSlopeSeries T c₀ ν B l L H = 0 := by
  simp only [treeSlopeSeries, coefficient_eq_zero_of_slopeGroup_empty T.cost c₀ ν B l _ hB,
    zero_mul, tsum_zero, mul_zero]

theorem cluster_series_eq_uniform {S : MixedSpec} (T : OrderedMixedTree S) (c₀ ν : ℝ)
    (Bs : Finset ℚ) (c : ℕ) (L H : ℂ)
    (hBs : ∀ B, (mixedSlopeGroup T.cost c₀ ν B).Nonempty → B ∈ Bs)
    (hc : (mixedCollisionCluster T.cost c₀ ν).card ≤ c) :
    (∑ B ∈ (mixedCollisionCluster T.cost c₀ ν).image (fun j => (T.cost j).2),
      Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) *
        ∑ l ∈ Finset.range (mixedSlopeGroup T.cost c₀ ν B).card,
          L ^ l * ∑' e : ℤ, mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e) =
      ∑ B ∈ Bs, ∑ l ∈ Finset.range c, treeSlopeSeries T c₀ ν B l L H := by
  classical
  let As := (mixedCollisionCluster T.cost c₀ ν).image (fun j => (T.cost j).2)
  have hsub : As ⊆ Bs := by
    intro B hB
    obtain ⟨j, hj, hjB⟩ := Finset.mem_image.mp hB
    exact hBs B ⟨j, Finset.mem_filter.mpr ⟨hj, hjB⟩⟩
  have hext (B : ℚ) :
      (∑ l ∈ Finset.range (mixedSlopeGroup T.cost c₀ ν B).card,
        treeSlopeSeries T c₀ ν B l L H) =
      ∑ l ∈ Finset.range c, treeSlopeSeries T c₀ ν B l L H := by
    have hcard : (mixedSlopeGroup T.cost c₀ ν B).card ≤ c :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hc
    apply Finset.sum_subset (Finset.range_mono hcard)
    intro l _ hl
    exact treeSlopeSeries_zero_of_card_le T c₀ ν B l L H
      (le_of_not_gt (by simpa only [Finset.mem_range] using hl))
  simp only [Finset.mul_sum, ← mul_assoc]
  change (∑ B ∈ As, ∑ l ∈ Finset.range (mixedSlopeGroup T.cost c₀ ν B).card,
    treeSlopeSeries T c₀ ν B l L H) = _
  simp_rw [hext]
  apply Finset.sum_subset hsub
  intro B _ hB
  apply Finset.sum_eq_zero
  intro l _
  apply treeSlopeSeries_zero_of_not_slope
  rintro ⟨j, hj⟩
  apply hB
  exact Finset.mem_image.mpr ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩

theorem chargeSlopeSeries_eq_tree_sum {S : MixedSpec} (c₀ ν : ℝ) (B : ℚ) (l : ℕ)
    (x : MixedCoefficientPoint S) (L H : ℂ)
    (hs : Summable (fun p : OrderedMixedTree S × ℤ =>
      ‖if ν ∈ mixedMainCharges p.1.cost c₀ then
        p.1.weight x * mixedSeparatedCoefficient p.1.cost c₀ ν B l p.2 * (H / L) ^ p.2 else 0‖)) :
    chargeSlopeSeries c₀ ν B l x L H =
      ∑' T : OrderedMixedTree S, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * treeSlopeSeries T c₀ ν B l L H else 0 := by
  classical
  unfold chargeSlopeSeries
  rw [regroup_tree_laurent c₀ ν B l x (H / L) hs, ← tsum_mul_left]
  apply tsum_congr
  intro T
  by_cases hT : ν ∈ mixedMainCharges T.cost c₀
  · simp only [if_pos hT, treeSlopeSeries]
    ring
  · simp only [if_neg hT, mul_zero]

theorem treeSlopeSeries_summable {S : MixedSpec} (c₀ ν : ℝ) (B : ℚ) (l : ℕ)
    (x : MixedCoefficientPoint S) (L H : ℂ)
    (hs : Summable (fun p : OrderedMixedTree S × ℤ =>
      ‖if ν ∈ mixedMainCharges p.1.cost c₀ then
        p.1.weight x * mixedSeparatedCoefficient p.1.cost c₀ ν B l p.2 * (H / L) ^ p.2 else 0‖)) :
    Summable (fun T : OrderedMixedTree S => if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * treeSlopeSeries T c₀ ν B l L H else 0) := by
  classical
  let f : OrderedMixedTree S → ℤ → ℂ := fun T e =>
    if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e else 0
  have hs' : Summable (Function.uncurry f) := hs.of_norm
  have hb : Summable (fun T : OrderedMixedTree S => if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * ∑' e : ℤ, mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e else 0) := by
    apply hs'.prod.congr
    intro T
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · simp only [Function.uncurry_apply_pair, f, if_pos hT, mul_assoc, tsum_mul_left]
    · simp only [Function.uncurry_apply_pair, f, if_neg hT, tsum_zero]
  apply (hb.mul_left (Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) * L ^ l)).congr
  intro T
  by_cases hT : ν ∈ mixedMainCharges T.cost c₀
  · simp only [if_pos hT, treeSlopeSeries]
    ring
  · simp only [if_neg hT, mul_zero]

theorem uniformChargeSeries_eq_tree_sum {S : MixedSpec} (c₀ ν : ℝ) (Bs : Finset ℚ)
    (c : ℕ) (x : MixedCoefficientPoint S) (L H : ℂ)
    (hs : ∀ B l, Summable (fun p : OrderedMixedTree S × ℤ =>
      ‖if ν ∈ mixedMainCharges p.1.cost c₀ then
        p.1.weight x * mixedSeparatedCoefficient p.1.cost c₀ ν B l p.2 * (H / L) ^ p.2 else 0‖)) :
    (∑ B ∈ Bs, ∑ l ∈ Finset.range c, chargeSlopeSeries c₀ ν B l x L H) =
      ∑' T : OrderedMixedTree S, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * (∑ B ∈ Bs, ∑ l ∈ Finset.range c, treeSlopeSeries T c₀ ν B l L H) else 0 := by
  classical
  let f : ℚ → ℕ → OrderedMixedTree S → ℂ := fun B l T =>
    if ν ∈ mixedMainCharges T.cost c₀ then T.weight x * treeSlopeSeries T c₀ ν B l L H else 0
  have hf (B : ℚ) (l : ℕ) : Summable (f B l) :=
    treeSlopeSeries_summable c₀ ν B l x L H (hs B l)
  have hfB (B : ℚ) : Summable (fun T => ∑ l ∈ Finset.range c, f B l T) :=
    (hasSum_sum (s := Finset.range c) (fun l _ => (hf B l).hasSum)).summable
  calc
    _ = ∑ B ∈ Bs, ∑ l ∈ Finset.range c, ∑' T : OrderedMixedTree S, f B l T := by
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro l _
      exact chargeSlopeSeries_eq_tree_sum c₀ ν B l x L H (hs B l)
    _ = ∑ B ∈ Bs, ∑' T : OrderedMixedTree S, ∑ l ∈ Finset.range c, f B l T := by
      apply Finset.sum_congr rfl
      intro B _
      exact (Summable.tsum_finsetSum (fun l _ => hf B l)).symm
    _ = ∑' T : OrderedMixedTree S, ∑ B ∈ Bs, ∑ l ∈ Finset.range c, f B l T :=
      (Summable.tsum_finsetSum (fun B _ => hfB B)).symm
    _ = _ := by
      apply tsum_congr
      intro T
      by_cases hT : ν ∈ mixedMainCharges T.cost c₀
      · simp only [f, if_pos hT, Finset.mul_sum]
      · simp only [f, if_neg hT, Finset.sum_const_zero]

theorem uniform_tree_series_summable {S : MixedSpec} (c₀ ν : ℝ) (Bs : Finset ℚ)
    (c : ℕ) (x : MixedCoefficientPoint S) (L H : ℂ)
    (hs : ∀ B l, Summable (fun p : OrderedMixedTree S × ℤ =>
      ‖if ν ∈ mixedMainCharges p.1.cost c₀ then
        p.1.weight x * mixedSeparatedCoefficient p.1.cost c₀ ν B l p.2 * (H / L) ^ p.2 else 0‖)) :
    Summable (fun T : OrderedMixedTree S => if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * (∑ B ∈ Bs, ∑ l ∈ Finset.range c, treeSlopeSeries T c₀ ν B l L H) else 0) := by
  classical
  have hf (B : ℚ) (l : ℕ) := treeSlopeSeries_summable c₀ ν B l x L H (hs B l)
  have hsum := hasSum_sum (s := Bs) (fun B _ =>
    hasSum_sum (s := Finset.range c) (fun l _ => (hf B l).hasSum))
  apply hsum.summable.congr
  intro T
  by_cases hT : ν ∈ mixedMainCharges T.cost c₀
  · simp only [if_pos hT, Finset.mul_sum]
  · simp only [if_neg hT, Finset.sum_const_zero]

end Hilbert16.MixedLayers.MixedSepExpansion
