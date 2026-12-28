import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:546–565,724–746`.

Set comparison factors1 on the main cluster and inverse denominator norms outside. hmargin gives the low bound2D and high bound4/A_j at A_j>2nu+1. Apply H.bound with J.main_pair and J.main_nonnegative, then rewrite the finite norm product. This is the disk product argument with its denominator premise exposed.
Constants: threshold2nu+1, decay4, weak bound max(1,2D), common product base max(1,8/fastLower). -/
theorem mixedSmall_outer_product_of_halfGap {S : MixedSpec} (H : ExplicitSortedProductCalculus) (J : MixedSmallCostControl S)
    (ν : ℝ) (hν : 0 ≤ ν) (T : OrderedMixedTree S) (B : ℚ) (h : ℂ)
    (hmargin : MixedSmallHalfGap T ν B h) :
    ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedSmallOuterPrefactor S ν *
      (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  classical
  let D : ℝ := (mixedRateDenominator S : ℝ)
  let C : Finset (Fin (T.eventCount + 1)) := mixedCollisionCluster T.cost 0 ν
  let E : Finset (Fin (T.eventCount + 1)) := Finset.univ \ C
  let A : Fin (T.eventCount + 1) → ℝ := fun j => mixedMainCost T.cost 0 j
  let d : Fin (T.eventCount + 1) → ℂ := fun j =>
    ((A j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h
  let f : Fin (T.eventCount + 1) → ℝ := fun j =>
    if j ∈ C then 1 else ‖d j‖⁻¹
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast J.denominator_positive
  have hmargin_out : ∀ j, j ∉ C →
      1 / (2 * D) ≤ ‖d j‖ ∧ |A j - ν| / 2 ≤ ‖d j‖ := by
    intro j hj
    simpa [d, A, C, D] using hmargin j hj
  have hA_nonneg : ∀ j, 0 ≤ A j := by
    intro j
    exact J.main_nonnegative T j
  have hpair : ∀ (j j' : Fin (T.eventCount + 1)),
      S.fastLower * |(j : ℝ) - (j' : ℝ)| ≤ A j + A j' := by
    intro j j'
    exact J.main_pair T j j'
  have hf_nonneg : ∀ j, 0 ≤ f j := by
    intro j
    dsimp [f]
    split_ifs
    · norm_num
    · positivity
  have hhigh : ∀ j, 2 * ν + 1 < A j → f j ≤ 4 / A j := by
    intro j hj
    have hjC : j ∉ C := by
      intro hc
      have hAj : A j = ν := by simpa [A, C, mixedCollisionCluster] using hc
      linarith [hν]
    have hm := hmargin_out j hjC
    have hdiff : 0 < A j - ν := by linarith [hj, hν]
    have hApos : 0 < A j := by linarith
    have hden : A j / 4 ≤ ‖d j‖ := by
      have habs : |A j - ν| = A j - ν := abs_of_pos hdiff
      have hgap : A j / 4 ≤ (A j - ν) / 2 := by linarith
      rw [habs] at hm
      exact hgap.trans hm.2
    have hrecip : 1 / ‖d j‖ ≤ 4 / A j := by
      calc
        1 / ‖d j‖ ≤ 1 / (A j / 4) :=
          one_div_le_one_div_of_le (by positivity) hden
        _ = 4 / A j := by field_simp
    simpa [f, hjC] using hrecip
  have hlow : ∀ j, A j ≤ 2 * ν + 1 → f j ≤ max 1 (2 * D) := by
    intro j hj
    by_cases hc : j ∈ C
    · simpa [f, hc] using (le_max_left 1 (2 * D))
    · have hm := (hmargin_out j hc).1
      have hrecip : 1 / ‖d j‖ ≤ 1 / (1 / (2 * D)) :=
        one_div_le_one_div_of_le (by positivity) hm
      have hbound : ‖d j‖⁻¹ ≤ 2 * D := by
        calc
          ‖d j‖⁻¹ = 1 / ‖d j‖ := by simp [one_div]
          _ ≤ 1 / (1 / (2 * D)) := hrecip
          _ = 2 * D := by field_simp
      simpa [f, hc] using (hbound.trans (le_max_right 1 (2 * D)))
  have hprod : (∏ j, f j) = ∏ j ∈ E, ‖d j‖⁻¹ := by
    calc
      (∏ j, f j) = ∏ j ∈ E, f j := by
        symm
        apply Finset.prod_subset
        · intro j hj
          exact Finset.mem_univ j
        · intro j hj hjE
          have hjC : j ∈ C := by
            by_contra hn
            exact hjE (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hn⟩)
          simp [f, hjC]
      _ = ∏ j ∈ E, ‖d j‖⁻¹ := by
        apply Finset.prod_congr rfl
        intro j hj
        have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
        simp [f, hjC]
  have hnorm : ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ = ∏ j ∈ E, ‖d j‖⁻¹ := by
    simp [mixedOuterFactor, d, A, C, E, norm_prod]
  have hcalc := H.bound S.fastLower 4 (2 * ν + 1) (max 1 (2 * D))
    S.fastLower_positive (by norm_num) (by linarith [hν]) T.eventCount A f
    hA_nonneg hpair hf_nonneg hhigh hlow
  rw [hnorm, ← hprod]
  simpa [mixedSmallOuterPrefactor, mixedSmallProductBase, pairProductPrefactor,
    pairProductBase, D] using hcalc

end Hilbert16.MixedLayers
