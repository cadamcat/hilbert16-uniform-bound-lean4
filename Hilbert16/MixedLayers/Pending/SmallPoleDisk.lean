import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–746`.

Choose one index of the slope group to identify ν and B with a cost pair. J.main_gap gives |A_j-ν|>=1/D, while J.mass_slope bounds |B_j-B| by 2K mass. On the displayed disk the perturbation is <=4K rho<=1/(8D). Triangle inequality gives both margins. Positivity follows from D>0 and the explicit sum of absolute slopes. Constants: rho=min(1,1/D)/(32(1+K)), K=mixedMassSlopeConstant; disk radius2rho/(1+mass); no tree-dependent change to rho. -/
theorem mixedSmall_pole_disk_margin {S : MixedSpec} (J : MixedSmallCostControl S) :
    0 < mixedSmallRatioRadius S ∧ ∀ (T : OrderedMixedTree S) ν B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h : ℂ,
    ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
    ∀ j ∉ mixedCollisionCluster T.cost 0 ν,
      1 / (2 * (mixedRateDenominator S : ℝ)) ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖ ∧
      |mixedMainCost T.cost 0 j - ν| / 2 ≤
        ‖((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖ := by
  have hD : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hK : 0 < mixedMassSlopeConstant S := by
    unfold mixedMassSlopeConstant
    positivity
  have hrho : 0 < mixedSmallRatioRadius S := by
    unfold mixedSmallRatioRadius
    positivity
  refine ⟨hrho, ?_⟩
  intro T ν B hg h hh j hj
  obtain ⟨g, hg⟩ := hg
  simp only [mixedSlopeGroup, Finset.mem_filter] at hg
  have hmain_g : mixedMainCost T.cost 0 g = ν := by
    simpa only [mixedCollisionCluster, Finset.mem_filter, Finset.mem_univ,
      true_and] using hg.1
  have hcost_g : ((T.cost g).1 : ℝ) = ν := by
    simpa only [mixedMainCost, zero_mul, add_zero] using hmain_g
  have hslope_g : (T.cost g).2 = B := hg.2
  have hmain_ne : (T.cost j).1 ≠ (T.cost g).1 := by
    intro hcost
    apply hj
    have hmain_eq : mixedMainCost T.cost 0 j = mixedMainCost T.cost 0 g := by
      simp [mixedMainCost, hcost]
    simp only [mixedCollisionCluster, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hmain_eq, hmain_g]
  have hgap : 1 / (mixedRateDenominator S : ℝ) ≤
      |mixedMainCost T.cost 0 j - ν| := by
    simpa only [mixedMainCost, zero_mul, add_zero, hcost_g] using
      J.main_gap T j g hmain_ne
  have hBbound : |(B : ℝ)| ≤ mixedMassSlopeConstant S * (T.mass : ℝ) := by
    rw [← hslope_g]
    exact J.mass_slope T g
  have hcoef : ‖(((T.cost j).2 - B : ℚ) : ℂ)‖ ≤
      2 * mixedMassSlopeConstant S * (T.mass : ℝ) := by
    calc
      ‖(((T.cost j).2 - B : ℚ) : ℂ)‖ =
          |((T.cost j).2 : ℝ) - (B : ℝ)| := by norm_cast
      _ ≤ |((T.cost j).2 : ℝ)| + |(B : ℝ)| := abs_sub _ _
      _ ≤ mixedMassSlopeConstant S * (T.mass : ℝ) +
          mixedMassSlopeConstant S * (T.mass : ℝ) :=
        add_le_add (J.mass_slope T j) hBbound
      _ = 2 * mixedMassSlopeConstant S * (T.mass : ℝ) := by ring
  have hm : 0 ≤ (T.mass : ℝ) := by positivity
  have hmden : 0 < 1 + (T.mass : ℝ) := by positivity
  have hmass_ratio : (T.mass : ℝ) / (1 + (T.mass : ℝ)) ≤ 1 := by
    apply (div_le_one hmden).2
    linarith
  have hpert_small : ‖(((T.cost j).2 - B : ℚ) : ℂ) * h‖ ≤
      4 * mixedMassSlopeConstant S * mixedSmallRatioRadius S := by
    rw [norm_mul]
    calc
      ‖(((T.cost j).2 - B : ℚ) : ℂ)‖ * ‖h‖ ≤
          (2 * mixedMassSlopeConstant S * (T.mass : ℝ)) *
            (2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ))) :=
        mul_le_mul hcoef hh (norm_nonneg _) (by positivity)
      _ = (4 * mixedMassSlopeConstant S * mixedSmallRatioRadius S) *
          ((T.mass : ℝ) / (1 + (T.mass : ℝ))) := by ring
      _ ≤ 4 * mixedMassSlopeConstant S * mixedSmallRatioRadius S :=
        (mul_le_mul_of_nonneg_left hmass_ratio
          (by positivity : 0 ≤ 4 * mixedMassSlopeConstant S * mixedSmallRatioRadius S)).trans_eq
          (by rw [mul_one])
  have hsmall : 4 * mixedMassSlopeConstant S * mixedSmallRatioRadius S ≤
      1 / (8 * (mixedRateDenominator S : ℝ)) := by
    rw [mixedSmallRatioRadius]
    have hmin : min 1 (1 / (mixedRateDenominator S : ℝ)) ≤
        1 / (mixedRateDenominator S : ℝ) := min_le_right _ _
    have hkratio : mixedMassSlopeConstant S /
        (1 + mixedMassSlopeConstant S) ≤ 1 := by
      apply (div_le_one (by linarith [hK])).2
      linarith [hK]
    calc
      4 * mixedMassSlopeConstant S *
          (min 1 (1 / (mixedRateDenominator S : ℝ)) /
            (32 * (1 + mixedMassSlopeConstant S))) ≤
          4 * mixedMassSlopeConstant S *
            ((1 / (mixedRateDenominator S : ℝ)) /
              (32 * (1 + mixedMassSlopeConstant S))) := by
        gcongr
      _ = (mixedMassSlopeConstant S / (1 + mixedMassSlopeConstant S)) *
          (1 / (8 * (mixedRateDenominator S : ℝ))) := by
        field_simp
        <;> ring
      _ ≤ 1 / (8 * (mixedRateDenominator S : ℝ)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hkratio
          (by positivity : 0 ≤ 1 / (8 * (mixedRateDenominator S : ℝ)))
  have hpert : ‖(((T.cost j).2 - B : ℚ) : ℂ) * h‖ ≤
      1 / (8 * (mixedRateDenominator S : ℝ)) := hpert_small.trans hsmall
  let a : ℝ := mixedMainCost T.cost 0 j - ν
  have hgap_a : 1 / (mixedRateDenominator S : ℝ) ≤ |a| := hgap
  have hD2 : 1 / (2 * (mixedRateDenominator S : ℝ)) =
      (1 / (mixedRateDenominator S : ℝ)) / 2 := by
    field_simp
  have hD8 : 1 / (8 * (mixedRateDenominator S : ℝ)) =
      (1 / (mixedRateDenominator S : ℝ)) / 8 := by
    field_simp
  have hpert_abs_half : ‖(((T.cost j).2 - B : ℚ) : ℂ) * h‖ ≤ |a| / 2 := by
    rw [hD8] at hpert
    have hgap8 : (1 / (mixedRateDenominator S : ℝ)) / 8 ≤ |a| / 8 := by
      linarith [hgap_a]
    have ha_nonneg : 0 ≤ |a| := abs_nonneg a
    linarith
  have hlower : |a| - ‖(((T.cost j).2 - B : ℚ) : ℂ) * h‖ ≤
      ‖((a : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h‖ := by
    have hnorm := norm_sub_norm_le ((a : ℝ) : ℂ)
      (((a : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h)
    rw [show ((a : ℝ) : ℂ) -
      (((a : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h) =
        -((((T.cost j).2 - B : ℚ) : ℂ) * h) by abel,
      norm_neg, Complex.norm_real, Real.norm_eq_abs] at hnorm
    linarith
  have hfirst : 1 / (2 * (mixedRateDenominator S : ℝ)) ≤
      |a| - ‖(((T.cost j).2 - B : ℚ) : ℂ) * h‖ := by
    rw [hD2]
    rw [hD8] at hpert
    have hgap8 : (1 / (mixedRateDenominator S : ℝ)) / 8 ≤ |a| / 8 := by
      linarith [hgap_a]
    have ha_nonneg : 0 ≤ |a| := abs_nonneg a
    linarith
  refine ⟨?_, ?_⟩
  · simpa [a] using hfirst.trans hlower
  · have hhalf : |a| / 2 ≤ |a| - ‖(((T.cost j).2 - B : ℚ) : ℂ) * h‖ := by
      linarith [hpert_abs_half]
    simpa [a] using hhalf.trans hlower

end Hilbert16.MixedLayers
