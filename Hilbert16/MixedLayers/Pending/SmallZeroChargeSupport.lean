import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:349–358,529–538,691–705`.

Extract a nonzero tree summand. J.main_pair forces a zero-main-charge cluster to have at most one gap (use mixedCollisionCluster_card_le at ν=0). A nonzero slope group therefore has multiplicity1, the other-slope inner list is empty, and the finite residue formula can only use l=k=0 and e>=0. J.negative_slope at that gap gives B>=0. Constants: special charge0 case needed to avoid a nonpositive head exponent; valid for arbitrary ordinary x. -/
private lemma exists_tree_of_mixedTreeSeparatedSum_ne_zero {S : MixedSpec} {c₀ ν : ℝ} {B : ℚ}
    {l : ℕ} {e : ℤ} {x : MixedCoefficientPoint S}
    (h : mixedTreeSeparatedSum (S := S) c₀ ν B l e x ≠ 0) :
    ∃ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ ∧
      T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  apply h
  have hzero : (fun T : OrderedMixedTree S =>
      if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0) =
      fun _ => (0 : ℂ) := by
    funext T
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · rw [if_pos hT, hcon T hT]
    · rw [if_neg hT]
  simp only [mixedTreeSeparatedSum]
  rw [hzero]
  simp

private lemma slopeGroup_nonempty_of_coefficient_ne_zero {S : MixedSpec} {ν : ℝ} {B : ℚ}
    {l : ℕ} {e : ℤ} {T : OrderedMixedTree S}
    (h : mixedSeparatedCoefficient T.cost 0 ν B l e ≠ 0) :
    (mixedSlopeGroup T.cost 0 ν B).Nonempty := by
  classical
  unfold mixedSeparatedCoefficient at h
  obtain ⟨k, hk, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
  exact Finset.card_pos.mp (by omega)

private lemma zeroCharge_coefficient_orders {S : MixedSpec} (J : MixedSmallCostControl S)
    {T : OrderedMixedTree S} {B : ℚ} {l : ℕ} {e : ℤ}
    (hcoef : mixedSeparatedCoefficient T.cost 0 0 B l e ≠ 0) :
    l = 0 ∧ 0 ≤ e := by
  classical
  let C := mixedCollisionCluster T.cost 0 0
  let G := mixedSlopeGroup T.cost 0 0 B
  have hGnon : G.Nonempty := by
    exact slopeGroup_nonempty_of_coefficient_ne_zero hcoef
  have hGsub : G ⊆ C := by
    change (mixedCollisionCluster T.cost 0 0).filter (fun j => (T.cost j).2 = B) ⊆
      mixedCollisionCluster T.cost 0 0
    exact Finset.filter_subset _ _
  have hCcard : C.card ≤ 1 := by
    simpa [C] using
      (mixedCollisionCluster_card_le (c₀ := 0) (ν := 0) S.fastLower_positive T
        (J.main_pair T))
  have hCpos : 0 < C.card := Finset.card_pos.mpr (hGnon.mono hGsub)
  have hCeq : C.card = 1 := by omega
  have hGeq : G.card = 1 := by
    have hGcard : G.card ≤ C.card := Finset.card_le_card hGsub
    have hGpos : 0 < G.card := Finset.card_pos.mpr hGnon
    omega
  have hsdiff : (C \ G).card = 0 := by
    have hdecomp : (C \ G).card + G.card = C.card :=
      Finset.card_sdiff_add_card_eq_card hGsub
    omega
  change (∑ k ∈ Finset.range (G.card - l),
      if 0 ≤ e + ((C \ G).card : ℤ) + k then
        iteratedDeriv k (mixedInnerFactor T.cost 0 0 B) 0 / (k.factorial : ℂ) *
          taylorCoeffTwo (mixedOuterFactor T.cost 0 0 B)
            (G.card - 1 - l - k)
            (e + ((C \ G).card : ℤ) + k).toNat / (l.factorial : ℂ)
      else 0) ≠ 0 at hcoef
  obtain ⟨k, hk, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoef
  have hkrange : k < G.card - l := Finset.mem_range.mp hk
  have hlk : l = 0 ∧ k = 0 := by rw [hGeq] at hkrange; omega
  have hsel : 0 ≤ e + ((C \ G).card : ℤ) + k := by
    by_contra hnot
    apply hterm
    simp [not_le.mp hnot]
  refine ⟨hlk.1, ?_⟩
  rw [hsdiff, hlk.2] at hsel
  omega

theorem mixedSmall_zeroCharge_support {S : MixedSpec} (J : MixedSmallCostControl S) :
    ∀ B l e x, mixedTreeSeparatedSum (S := S) 0 0 B l e x ≠ 0 →
      l = 0 ∧ 0 ≤ e ∧ 0 ≤ (B : ℝ) := by
  intro B l e x hx
  obtain ⟨T, _, hne⟩ := exists_tree_of_mixedTreeSeparatedSum_ne_zero (c₀ := 0) hx
  have hcoef : mixedSeparatedCoefficient T.cost 0 0 B l e ≠ 0 :=
    (mul_ne_zero_iff.mp hne).2
  have horders := zeroCharge_coefficient_orders J hcoef
  obtain ⟨g, hg⟩ := slopeGroup_nonempty_of_coefficient_ne_zero hcoef
  simp only [mixedSlopeGroup, Finset.mem_filter] at hg
  obtain ⟨hgc, hgB⟩ := hg
  have hmain : ((T.cost g).1 : ℝ) = 0 := by
    have hcv : mixedMainCost T.cost 0 g = 0 := by
      simpa only [mixedCollisionCluster, Finset.mem_filter, Finset.mem_univ, true_and] using hgc
    simpa only [mixedMainCost, zero_mul, add_zero] using hcv
  have hneg := J.negative_slope T g
  rw [hmain, hgB] at hneg
  refine ⟨horders.1, horders.2, ?_⟩
  simpa using hneg

end Hilbert16.MixedLayers
