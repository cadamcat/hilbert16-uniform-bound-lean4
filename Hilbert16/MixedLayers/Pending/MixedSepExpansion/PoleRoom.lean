import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # A common pole-free disk for a fixed main charge -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_uniform_poleRoom_radius {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ T : OrderedMixedTree S, ∀ B : ℚ,
      (mixedSlopeGroup T.cost c₀ ν B).Nonempty →
        Metric.ball (0 : ℂ) ρ ⊆ mixedSmallPoleRoom T.cost c₀ ν B := by
  obtain ⟨K₀, hK₀, hslope⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  have hfinite := mixedCost_finite hc₀ hrates (2 * ν + 1)
  obtain ⟨g, hg, hgap⟩ := exists_pos_le_of_finite
    ((hfinite.image fun p : ℚ × ℚ => |((p.1 : ℝ) + c₀ * (p.2 : ℝ)) - ν|).inter_of_left (Ioi 0))
    (fun x hx => hx.2)
  let ρ := min (1 / (8 * (K₀ + 1))) (g / (2 * (1 + K₀ * (3 * ν + 1))))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρK : 2 * K₀ * ρ ≤ 1 / 4 := by
    have h := min_le_left (1 / (8 * (K₀ + 1))) (g / (2 * (1 + K₀ * (3 * ν + 1))))
    change ρ ≤ _ at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hρg : K₀ * (3 * ν + 1) * ρ ≤ g / 2 := by
    have h := min_le_right (1 / (8 * (K₀ + 1))) (g / (2 * (1 + K₀ * (3 * ν + 1))))
    change ρ ≤ _ at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨ρ, hρ, ?_⟩
  intro T B hB δ hδ
  obtain ⟨j₀, hj₀⟩ := hB
  have hν₀ : mixedMainCost T.cost c₀ j₀ = ν := by
    simpa [mixedCollisionCluster] using (Finset.mem_filter.mp hj₀).1
  have hB₀ : (T.cost j₀).2 = B := (Finset.mem_filter.mp hj₀).2
  have hBbound : |(B : ℝ)| ≤ K₀ * ν := by
    simpa [hν₀, hB₀] using hslope T j₀
  have hδρ : ‖δ‖ ≤ ρ := (mem_ball_zero_iff.mp hδ).le
  intro j hj hzero
  have hnot : mixedMainCost T.cost c₀ j ≠ ν := by
    simpa [mixedCollisionCluster] using hj
  have hmain0 : 0 ≤ mixedMainCost T.cost c₀ j :=
    mixedMainCharge_nonneg hrates hc₀.le T (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hdiff : ‖(((T.cost j).2 - B : ℚ) : ℂ)‖ ≤ K₀ * (mixedMainCost T.cost c₀ j + ν) := by
    rw [Complex.norm_ratCast]
    push_cast
    calc |((T.cost j).2 : ℝ) - (B : ℝ)| ≤ |((T.cost j).2 : ℝ)| + |(B : ℝ)| := abs_sub _ _
      _ ≤ K₀ * mixedMainCost T.cost c₀ j + K₀ * ν := add_le_add (hslope T j) hBbound
      _ = _ := by ring
  have hpert : ‖(((T.cost j).2 - B : ℚ) : ℂ) * δ‖ ≤
      K₀ * (mixedMainCost T.cost c₀ j + ν) * ρ := by
    rw [norm_mul]
    exact mul_le_mul hdiff hδρ (norm_nonneg _) (by positivity)
  have hnorm : |mixedMainCost T.cost c₀ j - ν| ≤
      ‖(((T.cost j).2 - B : ℚ) : ℂ) * δ‖ := by
    have h := norm_sub_norm_le ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ)
      (-((((T.cost j).2 - B : ℚ) : ℂ) * δ))
    rw [norm_neg, sub_neg_eq_add, hzero, norm_zero, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  by_cases hlow : mixedMainCost T.cost c₀ j ≤ 2 * ν + 1
  · have hg' : g ≤ |mixedMainCost T.cost c₀ j - ν| := by
      apply hgap
      exact ⟨⟨T.cost j, ⟨T, j, rfl, hlow⟩, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr hnot)⟩
    have hsmall : K₀ * (mixedMainCost T.cost c₀ j + ν) * ρ ≤ g / 2 := by
      calc _ ≤ K₀ * (3 * ν + 1) * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK₀) hρ.le
        _ ≤ _ := hρg
    linarith
  · have hlarge : 2 * ν + 1 < mixedMainCost T.cost c₀ j := lt_of_not_ge hlow
    have hbase : mixedMainCost T.cost c₀ j / 2 ≤ |mixedMainCost T.cost c₀ j - ν| := by
      rw [abs_of_pos (by linarith)]
      linarith
    have hsmall : K₀ * (mixedMainCost T.cost c₀ j + ν) * ρ ≤ mixedMainCost T.cost c₀ j / 4 := by
      calc _ ≤ (2 * K₀ * ρ) * mixedMainCost T.cost c₀ j := by nlinarith
        _ ≤ (1 / 4) * mixedMainCost T.cost c₀ j := mul_le_mul_of_nonneg_right hρK hmain0
        _ = _ := by ring
    linarith

end Hilbert16.MixedLayers.MixedSepExpansion
