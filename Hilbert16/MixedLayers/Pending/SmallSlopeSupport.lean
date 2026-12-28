import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- A nonzero separated tree sum has a nonzero summand, whose weighted residue coefficient
is then nonzero as well. Source: `08-mixed.tex:349–358,691–705`. -/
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

/-- A nonzero separated residue coefficient has a nonempty slope group: the finite sum of
`mixedSeparatedCoefficient` is indexed by `range (card - l)`, and its multiplicity exceeds
the clock power. Source: `08-mixed.tex:349–358,529–538`. -/
private lemma slopeGroup_nonempty_of_coefficient_ne_zero {S : MixedSpec} {ν : ℝ} {B : ℚ}
    {l : ℕ} {e : ℤ} {T : OrderedMixedTree S}
    (h : mixedSeparatedCoefficient T.cost 0 ν B l e ≠ 0) :
    (mixedSlopeGroup T.cost 0 ν B).Nonempty := by
  classical
  unfold mixedSeparatedCoefficient at h
  obtain ⟨k, hk, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
  exact Finset.card_pos.mp (by omega)

/-- Source: `08-mixed.tex:349–358,691–705`.

If every summand were zero the tsum would be zero. A nonzero summand has a nonzero separated residue coefficient, hence a nonempty slope group (otherwise its defining finite range is empty). Choose a group index g: its main cost is ν and slope is B. J.lattice supplies the integer numerator and J.negative_slope supplies the one-sided bound. Constants: pure coefficient support for the ORIGINAL sum, all ordinary points x; no summability assumption is required to extract a nonzero summand. -/
theorem mixedSmall_separated_slope_support {S : MixedSpec} (J : MixedSmallCostControl S) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ B l e x, mixedTreeSeparatedSum (S := S) 0 ν B l e x ≠ 0 →
      (∃ z : ℤ, B = (z : ℚ) / (mixedRateDenominator S : ℚ)) ∧
        -(mixedNegativeSlopeConstant S * ν) ≤ (B : ℝ) := by
  intro ν _ B l e x hx
  obtain ⟨T, _, hne⟩ := exists_tree_of_mixedTreeSeparatedSum_ne_zero (c₀ := 0) hx
  have hcoef : mixedSeparatedCoefficient T.cost 0 ν B l e ≠ 0 :=
    (mul_ne_zero_iff.mp hne).2
  obtain ⟨g, hg⟩ := slopeGroup_nonempty_of_coefficient_ne_zero hcoef
  simp only [mixedSlopeGroup, Finset.mem_filter] at hg
  obtain ⟨hgc, hgB⟩ := hg
  have hmain : ((T.cost g).1 : ℝ) = ν := by
    have hcv : mixedMainCost T.cost 0 g = ν := by
      simpa only [mixedCollisionCluster, Finset.mem_filter, Finset.mem_univ, true_and] using hgc
    simpa only [mixedMainCost, zero_mul, add_zero] using hcv
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := (J.lattice T g).2
    exact ⟨z, by rw [← hgB]; exact hz⟩
  · have hneg := J.negative_slope T g
    rw [hmain, hgB] at hneg
    exact hneg

end Hilbert16.MixedLayers
