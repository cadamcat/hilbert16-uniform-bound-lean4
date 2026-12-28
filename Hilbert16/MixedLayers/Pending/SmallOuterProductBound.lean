import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private theorem mixedSmall_norm_inv_le_of_le {z : ℂ} {c : ℝ}
    (hc : 0 < c) (h : c ≤ ‖z‖) : ‖z⁻¹‖ ≤ 1 / c := by
  rw [norm_inv, one_div]
  exact inv_anti₀ hc h

/-- Source: `08-mixed.tex:546–565,737–746`.

Set f_j=1 on the main cluster and the inverse denominator norm otherwise. P.denominator_margin gives f<=2D outside, and f<=4/A_j when A_j>2ν+1. Cluster entries have A_j=ν and remain in the low set. Apply H.bound at threshold2ν+1 with J.main_nonnegative and J.main_pair; norm_prod identifies the actual outer product. Constants: lambda=S.fastLower, decay4, N=2ν+1, weak bound max(1,2D); common exponential base max(1,8/lambda). -/
theorem mixedSmall_outer_product_factorial_bound {S : MixedSpec}
    (H : ExplicitSortedProductCalculus) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (ν : ℝ) (hν : 0 ≤ ν) (T : OrderedMixedTree S) (B : ℚ)
    (hg : (mixedSlopeGroup T.cost 0 ν B).Nonempty) (h : ℂ)
    (hh : ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ))) :
    ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedSmallOuterPrefactor S ν *
      (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  set A : Fin (T.eventCount + 1) → ℝ := fun j => mixedMainCost T.cost 0 j
  set C := mixedCollisionCluster T.cost 0 ν
  set d : Fin (T.eventCount + 1) → ℂ := fun j =>
    ((A j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h
  set W : ℝ := max 1 (2 * (mixedRateDenominator S : ℝ))
  set f : Fin (T.eventCount + 1) → ℝ := fun j =>
    if j ∈ C then 1 else ‖(d j)⁻¹‖
  have hN : 0 < 2 * ν + 1 := by linarith
  have hD : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hA_nonneg : ∀ j, 0 ≤ A j := by
    intro j
    exact J.main_nonnegative T j
  have hA_pair : ∀ j j' : Fin (T.eventCount + 1),
      S.fastLower * |(j : ℝ) - (j' : ℝ)| ≤ A j + A j' := by
    intro j j'
    exact J.main_pair T j j'
  have hmargin (j : Fin (T.eventCount + 1)) (hj : j ∉ C) :
      1 / (2 * (mixedRateDenominator S : ℝ)) ≤ ‖d j‖ ∧
      |A j - ν| / 2 ≤ ‖d j‖ := by
    have hj' : j ∉ mixedCollisionCluster T.cost 0 ν := by
      simpa [C] using hj
    simpa [A, d] using (P.denominator_margin T ν B hg h hh j hj')
  have hW_left : 1 ≤ W := le_max_left _ _
  have hW_right : 2 * (mixedRateDenominator S : ℝ) ≤ W := le_max_right _ _
  have hflow : ∀ j, A j ≤ 2 * ν + 1 → f j ≤ W := by
    intro j hjlow
    by_cases hjC : j ∈ C
    · simp [f, hjC]
      exact hW_left
    · have hm := (hmargin j hjC).1
      have hc : 0 < 1 / (2 * (mixedRateDenominator S : ℝ)) := by positivity
      have hinv := mixedSmall_norm_inv_le_of_le hc hm
      calc
        f j = ‖(d j)⁻¹‖ := by simp [f, hjC]
        _ ≤ 1 / (1 / (2 * (mixedRateDenominator S : ℝ))) := hinv
        _ = 2 * (mixedRateDenominator S : ℝ) := by field_simp
        _ ≤ W := hW_right
  have hfhigh : ∀ j, 2 * ν + 1 < A j → f j ≤ 4 / A j := by
    intro j hjhigh
    have hjC : j ∉ C := by
      intro hj
      have hAj : A j = ν := by
        simpa [C, A, mixedCollisionCluster] using hj
      linarith
    have hm := (hmargin j hjC).2
    have hdiff : 0 ≤ A j - ν := by linarith
    have hquarter : A j / 4 ≤ |A j - ν| / 2 := by
      rw [abs_of_nonneg hdiff]
      linarith
    have hden : A j / 4 ≤ ‖d j‖ := hquarter.trans hm
    have hc : 0 < A j / 4 := by linarith
    have hinv := mixedSmall_norm_inv_le_of_le hc hden
    calc
      f j = ‖(d j)⁻¹‖ := by simp [f, hjC]
      _ ≤ 1 / (A j / 4) := hinv
      _ = 4 / A j := by field_simp
  have hfnn : ∀ j, 0 ≤ f j := by
    intro j
    by_cases hjC : j ∈ C
    · simp [f, hjC]
    · simp [f, hjC]
  have hbound := H.bound S.fastLower 4 (2 * ν + 1) W S.fastLower_positive
    (by norm_num) hN T.eventCount A f hA_nonneg hA_pair hfnn hfhigh hflow
  have hprodOut :
      (∏ j ∈ Finset.univ \ C, ‖(d j)⁻¹‖) = ∏ j, f j := by
    rw [← Finset.prod_sdiff (Finset.subset_univ C) (f := f),
      Finset.prod_eq_one (s := C) (fun j hj => by simp [f, hj]), mul_one]
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
    simp [f, hjC]
  have hnorm : ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ =
      ∏ j ∈ Finset.univ \ C, ‖(d j)⁻¹‖ := by
    simp [mixedOuterFactor, A, C, d, norm_prod]
  calc
    ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ = ∏ j ∈ Finset.univ \ C, ‖(d j)⁻¹‖ := hnorm
    _ = ∏ j, f j := hprodOut
    _ ≤ pairProductPrefactor S.fastLower 4 (2 * ν + 1) W *
        (pairProductBase S.fastLower 4 ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) := hbound
    _ = mixedSmallOuterPrefactor S ν *
        (mixedSmallProductBase S ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) := by
      simp [mixedSmallOuterPrefactor, mixedSmallProductBase, W]

end Hilbert16.MixedLayers
