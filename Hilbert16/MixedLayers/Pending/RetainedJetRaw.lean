import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:546–565`.

R.outerJet_bound keeps the actual product and inverse-denominator sum. Every high inverse is<=4/A_j<=4 since A_j>2nu+1>=1; every low inverse is<=delta inverse. The sum is at most(r+1)*max(4,delta inverse). Use hproduct for the product.
Constants: fixed q; no angular loss per event in the product base. -/
theorem mixedRetained_outerJet_raw_bound {S : MixedSpec} (R : MixedSmallResidueCalculus) (hhigh : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h,
    MixedRetainedSector S B h → ∀ j, 2 * ν + 1 < mixedMainCost T.cost 0 j →
      mixedMainCost T.cost 0 j / 4 ≤ ‖mixedRetainedDenominator T ν B h j‖)
    (hproduct : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta →
    ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedRetainedWeakPrefactor S ν delta *
      (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta → ∀ q,
    ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤ mixedRetainedWeakPrefactor S ν delta *
      (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) *
        (((T.eventCount + 1 : ℕ) : ℝ) * max 4 delta⁻¹) ^ q := by
  classical
  intro ν hν T B h delta hdelta hsector hmargin q
  let J : Finset (Fin (T.eventCount + 1)) := Finset.univ \ mixedCollisionCluster T.cost 0 ν
  let d : Fin (T.eventCount + 1) → ℂ := mixedRetainedDenominator T ν B h
  let M : ℝ := max 4 delta⁻¹
  let N : ℝ := ((T.eventCount + 1 : ℕ) : ℝ) * M
  have hM : 0 ≤ M := by
    dsimp [M]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hterm (j : Fin (T.eventCount + 1)) (hj : j ∈ J) :
      ‖(d j)⁻¹‖ ≤ M := by
    have hnot : j ∉ mixedCollisionCluster T.cost 0 ν := (Finset.mem_sdiff.mp hj).2
    by_cases hhighj : 2 * ν + 1 < mixedMainCost T.cost 0 j
    · have hApos : 0 < mixedMainCost T.cost 0 j := by linarith
      have hAone : 1 < mixedMainCost T.cost 0 j := by linarith
      have hden : mixedMainCost T.cost 0 j / 4 ≤ ‖d j‖ := by
        simpa [d] using hhigh ν hν T B h hsector j hhighj
      have hdenpos : 0 < ‖d j‖ := by
        have hA4 : 0 < mixedMainCost T.cost 0 j / 4 := by positivity
        exact lt_of_lt_of_le hA4 hden
      calc
        ‖(d j)⁻¹‖ = ‖d j‖⁻¹ := norm_inv _
        _ ≤ (mixedMainCost T.cost 0 j / 4)⁻¹ := by
          simpa only [one_div] using
            (one_div_le_one_div_of_le (by positivity) hden)
        _ = 4 / mixedMainCost T.cost 0 j := by
          field_simp [ne_of_gt hApos]
        _ ≤ 4 := by
          apply (div_le_iff₀ hApos).2
          nlinarith
        _ ≤ M := by
          dsimp [M]
          exact le_trans (le_max_left _ _) (le_rfl)
    · have hlow : mixedMainCost T.cost 0 j ≤ 2 * ν + 1 := le_of_not_gt hhighj
      have hden : delta ≤ ‖d j‖ := by
        simpa [d] using hmargin j hnot hlow
      calc
        ‖(d j)⁻¹‖ = ‖d j‖⁻¹ := norm_inv _
        _ ≤ delta⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le hdelta hden
        _ ≤ M := by
          dsimp [M]
          exact le_max_right _ _
  have hcardNat : J.card ≤ T.eventCount + 1 := by
    calc
      J.card ≤ Fintype.card (Fin (T.eventCount + 1)) := Finset.card_le_univ J
      _ = T.eventCount + 1 := by simp
  have hcard : (J.card : ℝ) ≤ ((T.eventCount + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hsum : (∑ j ∈ J, ‖(d j)⁻¹‖) ≤ N := by
    calc
      (∑ j ∈ J, ‖(d j)⁻¹‖) ≤ ∑ j ∈ J, M :=
        Finset.sum_le_sum (fun j hj => hterm j hj)
      _ = (J.card : ℝ) * M := by simp
      _ ≤ N := by
        dsimp [N]
        exact mul_le_mul_of_nonneg_right hcard hM
  have hpow : (∑ j ∈ J, ‖(d j)⁻¹‖) ^ q ≤ N ^ q := by
    apply pow_le_pow_left₀
    · exact Finset.sum_nonneg (fun j hj => norm_nonneg _)
    · exact hsum
  have hjet :
      ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤
        (∏ j ∈ J, ‖(d j)⁻¹‖) * (∑ j ∈ J, ‖(d j)⁻¹‖) ^ q := by
    simpa [J, d, mixedRetainedDenominator] using
      (R.outerJet_bound T.cost 0 ν B q h)
  have hfactor : (∏ j ∈ J, ‖(d j)⁻¹‖) =
      ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ := by
    simp [J, d, mixedOuterFactor, mixedRetainedDenominator, norm_prod]
  have hprod := hproduct ν hν T B h delta hdelta hsector hmargin
  have hN : 0 ≤ N := by
    dsimp [N]
    exact mul_nonneg (Nat.cast_nonneg _) hM
  calc
    ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤
        (∏ j ∈ J, ‖(d j)⁻¹‖) * (∑ j ∈ J, ‖(d j)⁻¹‖) ^ q := hjet
    _ = ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ *
        (∑ j ∈ J, ‖(d j)⁻¹‖) ^ q := by rw [hfactor]
    _ ≤ ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ * N ^ q :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ ≤ (mixedRetainedWeakPrefactor S ν delta *
          (mixedSmallProductBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ))) * N ^ q :=
      mul_le_mul_of_nonneg_right hprod (pow_nonneg hN q)
    _ = mixedRetainedWeakPrefactor S ν delta *
          (mixedSmallProductBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) *
          (((T.eventCount + 1 : ℕ) : ℝ) * max 4 delta⁻¹) ^ q := by
      simp [N, M]

end Hilbert16.MixedLayers
