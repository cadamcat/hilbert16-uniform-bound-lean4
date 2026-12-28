import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:596–609`.

Choose a slope-group gap with main cost nu. J.main_gap gives abs(A_j-nu)>=1/D outside the cluster. Apply haff at a=A_j-nu,b=B_j-B and divide by norm(h)>0. Nonzero Im(h) and D>0 give positivity of the margin.
Constants: delta=abs(Im h)/(D*norm h), arbitrarily close to the real direction. -/
theorem mixedRetained_angular_margin {S : MixedSpec} (J : MixedSmallCostControl S)
    (haff : ∀ (a b : ℝ) (h : ℂ), |a| * |h.im| ≤ ‖(a : ℂ) + (b : ℂ) * h‖ * ‖h‖) : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h : ℂ, h ≠ 0 → h.im ≠ 0 →
    0 < |h.im| / ((mixedRateDenominator S : ℝ) * ‖h‖) ∧
      MixedRetainedLowMargin T ν B h (|h.im| / ((mixedRateDenominator S : ℝ) * ‖h‖)) := by
  intro ν hν T B hgroup h hne himne
  have hD : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hne
  have him : 0 < |h.im| := abs_pos.mpr himne
  have hmargin : 0 < |h.im| / ((mixedRateDenominator S : ℝ) * ‖h‖) := by
    positivity
  refine ⟨hmargin, ?_⟩
  intro j hjout hjlow
  obtain ⟨j₀, hj₀⟩ := hgroup
  simp only [mixedSlopeGroup, Finset.mem_filter] at hj₀
  obtain ⟨hj₀cluster, hj₀slope⟩ := hj₀
  have hj₀main : mixedMainCost T.cost 0 j₀ = ν := by
    simpa [mixedCollisionCluster] using hj₀cluster
  have hcost_ne : (T.cost j).1 ≠ (T.cost j₀).1 := by
    intro hcost
    apply hjout
    have hmain : mixedMainCost T.cost 0 j = ν := by
      calc
        mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) := by simp [mixedMainCost]
        _ = ((T.cost j₀).1 : ℝ) := congrArg (fun x : ℚ => (x : ℝ)) hcost
        _ = mixedMainCost T.cost 0 j₀ := by simp [mixedMainCost]
        _ = ν := hj₀main
    simpa [mixedCollisionCluster] using hmain
  have hgap := J.main_gap T j j₀ hcost_ne
  have hj₀cast : ((T.cost j₀).1 : ℝ) = ν := by
    simpa [mixedMainCost] using hj₀main
  have hgap' : 1 / (mixedRateDenominator S : ℝ) ≤
      |mixedMainCost T.cost 0 j - ν| := by
    rw [← hj₀cast]
    simpa [mixedMainCost] using hgap
  let a : ℝ := mixedMainCost T.cost 0 j - ν
  let b : ℝ := ((T.cost j).2 : ℝ) - (B : ℝ)
  have hdenom : |a| * |h.im| ≤ ‖mixedRetainedDenominator T ν B h j‖ * ‖h‖ := by
    simpa [a, b, mixedRetainedDenominator, mixedMainCost, Rat.cast_sub] using haff a b h
  have hmul : (1 / (mixedRateDenominator S : ℝ)) * |h.im| ≤ |a| * |h.im| :=
    mul_le_mul_of_nonneg_right (by simpa [a] using hgap') (abs_nonneg _)
  have hdiv : ((1 / (mixedRateDenominator S : ℝ)) * |h.im|) / ‖h‖ ≤
      (|a| * |h.im|) / ‖h‖ := div_le_div_of_nonneg_right hmul (le_of_lt hnorm)
  have hdiv' : (|a| * |h.im|) / ‖h‖ ≤ ‖mixedRetainedDenominator T ν B h j‖ :=
    (div_le_iff₀ hnorm).2 (by simpa [mul_comm] using hdenom)
  have hfrac : |h.im| / ((mixedRateDenominator S : ℝ) * ‖h‖) =
      ((1 / (mixedRateDenominator S : ℝ)) * |h.im|) / ‖h‖ := by
    field_simp
  rw [hfrac]
  exact hdiv.trans hdiv'

end Hilbert16.MixedLayers
