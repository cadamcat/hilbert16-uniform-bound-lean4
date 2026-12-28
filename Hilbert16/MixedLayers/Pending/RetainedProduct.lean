import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:546–565`.

Set comparison factors1 on the main cluster and inverse denominator norms outside. hhigh gives4/A_j at high costs and hmargin gives delta inverse at low costs. Apply H.bound at2nu+1 with J.main_pair/nonnegative; identify the full product with the outside norm product.
Constants: event base max(1,8/fastLower) independent of delta; only the finite weak prefactor depends on delta. -/
theorem mixedRetained_outer_product_bound {S : MixedSpec} (H : ExplicitSortedProductCalculus) (J : MixedSmallCostControl S)
    (hhigh : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h,
    MixedRetainedSector S B h → ∀ j, 2 * ν + 1 < mixedMainCost T.cost 0 j →
      mixedMainCost T.cost 0 j / 4 ≤ ‖mixedRetainedDenominator T ν B h j‖) : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta →
    ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedRetainedWeakPrefactor S ν delta *
      (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  classical
  intro ν hν T B h delta hdelta hsector hmargin
  let C := mixedCollisionCluster T.cost 0 ν
  let A : Fin (T.eventCount + 1) → ℝ := fun j => mixedMainCost T.cost 0 j
  let D : Fin (T.eventCount + 1) → ℂ := fun j => mixedRetainedDenominator T ν B h j
  let N : ℝ := 2 * ν + 1
  let f : Fin (T.eventCount + 1) → ℝ := fun j =>
    if j ∈ C then 1 else ‖(D j)⁻¹‖
  have hmemC : ∀ j, j ∈ C ↔ A j = ν := by
    intro j
    simp [C, A, mixedCollisionCluster]
  have hNpos : 0 < N := by dsimp [N]; linarith
  have hf_nonneg : ∀ j, 0 ≤ f j := by
    intro j
    by_cases hj : j ∈ C
    · simp [f, hj]
    · simp [f, hj]
  have hf_high : ∀ j, N < A j → f j ≤ 4 / A j := by
    intro j hjN
    have hjC : j ∉ C := by
      intro hj
      have hAj := (hmemC j).mp hj
      dsimp [N] at hjN
      dsimp [A] at hAj
      linarith
    have hden := hhigh ν hν T B h hsector j (by simpa [N, A] using hjN)
    have hApos : 0 < A j := lt_trans hNpos hjN
    have hquart : 0 < A j / 4 := by positivity
    have hinv : ‖(D j)⁻¹‖ ≤ 4 / A j := by
      rw [norm_inv]
      calc
        ‖D j‖⁻¹ ≤ (A j / 4)⁻¹ := inv_anti₀ hquart hden
        _ = 4 / A j := by field_simp [ne_of_gt hApos]
    simp [f, hjC]
    simpa only [norm_inv] using hinv
  have hf_low : ∀ j, A j ≤ N → f j ≤ max 1 delta⁻¹ := by
    intro j hjN
    by_cases hjC : j ∈ C
    · simpa [f, hjC] using (le_max_left (1 : ℝ) delta⁻¹)
    · have hm := hmargin j hjC (by simpa [A, N] using hjN)
      have hinv : ‖(D j)⁻¹‖ ≤ delta⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ hdelta hm
      simp only [f, hjC]
      exact hinv.trans (le_max_right 1 delta⁻¹)
  have hsort := H.bound S.fastLower 4 N (max 1 delta⁻¹)
    S.fastLower_positive (by norm_num) hNpos T.eventCount A f
    (fun j => J.main_nonnegative T j)
    (fun j j' => J.main_pair T j j') hf_nonneg hf_high hf_low
  have hfactor_prod : (∏ j, f j) =
      ∏ j ∈ Finset.univ \ C, ‖(D j)⁻¹‖ := by
    rw [← Finset.prod_sdiff (Finset.subset_univ C) (f := f)]
    rw [Finset.prod_eq_one (s := C) (fun j hj => by simp [f, hj])]
    simp only [mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
    simp [f, hjC]
  have hnorm_outer : ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤
      ∏ j ∈ Finset.univ \ C, ‖(D j)⁻¹‖ := by
    simpa [mixedOuterFactor, C, D, mixedRetainedDenominator] using
      (Finset.norm_prod_le (Finset.univ \ C) (fun j => (D j)⁻¹))
  calc
    ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤
        ∏ j ∈ Finset.univ \ C, ‖(D j)⁻¹‖ := hnorm_outer
    _ = ∏ j, f j := hfactor_prod.symm
    _ ≤ mixedRetainedWeakPrefactor S ν delta *
        (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
      simpa [mixedRetainedWeakPrefactor, mixedSmallProductBase, N] using hsort

end Hilbert16.MixedLayers
