import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:536–553,724–746`.

Choose a gap in the nonempty slope group, hence main cost nu. J.main_gap bounds every outside main difference by1/D. Apply haff to that real difference and the real slope difference. The positive lattice margin proves membership in the original pole room.
Constants: the same half-gap bounds as on the shrinking disks; no control of the slope difference needed. -/
theorem mixedSmall_transverse_margin {S : MixedSpec} (J : MixedSmallCostControl S)
    (haff : ∀ (a b : ℝ) (h : ℂ), h ∈ mixedSmallTransverse →
      |a| / 2 ≤ ‖(a : ℂ) + (b : ℂ) * h‖) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h ∈ mixedSmallTransverse,
      h ∈ mixedSmallPoleRoom T.cost 0 ν B ∧ MixedSmallHalfGap T ν B h := by
  intro ν hν T B hg h hh
  rcases hg with ⟨g, hg⟩
  simp only [mixedSlopeGroup, Finset.mem_filter] at hg
  obtain ⟨hgc, hgB⟩ := hg
  have hmain : ((T.cost g).1 : ℝ) = ν := by
    have hcv : mixedMainCost T.cost 0 g = ν := by
      simpa only [mixedCollisionCluster, Finset.mem_filter, Finset.mem_univ,
        true_and] using hgc
    simpa only [mixedMainCost, zero_mul, add_zero] using hcv
  have hD : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hmargin : ∀ j ∉ mixedCollisionCluster T.cost 0 ν,
      1 / (2 * (mixedRateDenominator S : ℝ)) ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) +
          (((T.cost j).2 - B : ℚ) : ℂ) * h‖ ∧
      |mixedMainCost T.cost 0 j - ν| / 2 ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) +
          (((T.cost j).2 - B : ℚ) : ℂ) * h‖ := by
    intro j hj
    have hmain_ne : mixedMainCost T.cost 0 j ≠ ν := by
      intro hEq
      apply hj
      simpa only [mixedCollisionCluster, Finset.mem_filter, Finset.mem_univ,
        true_and] using hEq
    have hcost_ne : (T.cost j).1 ≠ (T.cost g).1 := by
      intro heq
      apply hmain_ne
      simpa [mixedMainCost, hmain, heq]
    have hgap := J.main_gap T j g hcost_ne
    have hgap' : 1 / (mixedRateDenominator S : ℝ) ≤
        |mixedMainCost T.cost 0 j - ν| := by
      simpa only [mixedMainCost, zero_mul, add_zero, hmain] using hgap
    have ha := haff (mixedMainCost T.cost 0 j - ν)
      (((T.cost j).2 - B : ℚ) : ℝ) h hh
    have ha' : |mixedMainCost T.cost 0 j - ν| / 2 ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) +
          (((T.cost j).2 - B : ℚ) : ℂ) * h‖ := by
      simpa only [Rat.cast_sub, Complex.ofReal_sub, Complex.ofReal_ratCast] using ha
    constructor
    · calc
        1 / (2 * (mixedRateDenominator S : ℝ)) =
            (1 / (mixedRateDenominator S : ℝ)) / 2 := by
          field_simp [ne_of_gt hD]
          <;> ring
        _ ≤ |mixedMainCost T.cost 0 j - ν| / 2 :=
          div_le_div_of_nonneg_right hgap' (by norm_num)
        _ ≤ _ := ha'
    · exact ha'
  refine ⟨?_, ?_⟩
  · intro j hj hz
    have hm := (hmargin j hj).1
    have hpos : 0 < 1 / (2 * (mixedRateDenominator S : ℝ)) := by positivity
    rw [hz, norm_zero] at hm
    exact (not_le_of_gt hpos) hm
  · intro j hj
    exact hmargin j hj

end Hilbert16.MixedLayers
