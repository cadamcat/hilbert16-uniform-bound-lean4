import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.ConeConvolution
import Hilbert16.MixedLayers.Pending.ConeConvolutionSplit
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.DetuningSplit
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The sorted-cost estimate of the ordered convolutions on the comparable domain
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- A complex factor times a real number of absolute value at most `K`: the imaginary and the real part are bounded by
`K` times the absolute values of the corresponding parts of the factor. -/
private theorem mixed_mul_ofReal_part_bounds (z : ℂ) {x K : ℝ} (hx : |x| ≤ K) :
    |(z * (x : ℂ)).im| ≤ |z.im| * K ∧ |(z * (x : ℂ)).re| ≤ |z.re| * K := by
  have him : (z * (x : ℂ)).im = z.im * x := by simp [Complex.mul_im]
  have hre : (z * (x : ℂ)).re = z.re * x := by simp [Complex.mul_re]
  refine ⟨?_, ?_⟩
  · rw [him, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  · rw [hre, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- The sorted-cost bound of the ordered convolutions, on the comparable domain whose detuning clause bounds only the
real part of `W - c₀ L` (`08-mixed.tex:217–246`). Source: `08-mixed.tex:345–452,489–517`. -/
theorem mixed_contour_conv_split (D : MixedRoomData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      ∃ T₀ κ₀ δ₀ : ℝ, 1 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧ 2 * δ₀ ≤ c₀ ∧
        ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1‖ ≤
            K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ) := by
  by_cases ha : 0 < D.fastLower
  swap
  · refine ⟨1, le_rfl, fun S hS => ?_⟩
    exact absurd (hS ▸ S.fastLower_positive : 0 < D.fastLower) ha
  obtain ⟨K, s, κ, T₁, hK, hs, hκ, hG⟩ := exists_convolution_cone_bound_split D.fastLower ha
  refine ⟨K, hK, fun S hS c₀ hc₀ hrates hfast => ?_⟩
  have haS : S.fastLower = D.fastLower := by rw [← hS]; rfl
  obtain ⟨K₀, hK₀, hslope⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  set δ₀ := min (c₀ / 2) (κ / (2 * (K₀ + 1))) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (half_pos hc₀) (div_pos hκ (by linarith))
  have hδ₀le : δ₀ ≤ c₀ / 2 := min_le_left _ _
  have hKδ : δ₀ * (2 * (K₀ + 1)) ≤ κ := by
    have h := min_le_right (c₀ / 2) (κ / (2 * (K₀ + 1)))
    rw [← hδ₀] at h
    exact (le_div_iff₀ (by linarith)).mp h
  refine ⟨max T₁ 1, s, δ₀, le_max_right _ _, hs, hδ₀pos, by linarith, ?_⟩
  intro T p hp
  obtain ⟨⟨hT, hsec⟩, hratio, hdet⟩ := hp
  have hre : 0 < p.1.re := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT.le)
  have hL0 : p.1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hρ : 0 ≤ p.1.re / ‖p.1‖ := div_nonneg hre.le (norm_nonneg _)
  obtain ⟨hIm, hRe⟩ := detuning_ratio_split_bounds hre hratio hdet
  set ν : Fin (T.eventCount + 1) → ℝ := fun j => mixedMainCost T.cost c₀ j with hν
  have hν0 : ∀ j, 0 ≤ ν j := fun j => mixedMainCharge_nonneg hrates hc₀.le T
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hpair : ∀ j j' : Fin (T.eventCount + 1), D.fastLower * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j' := by
    intro j j'
    have := mixedMainCost_pair_lower hrates hfast hc₀.le T j j'
    rwa [haS] at this
  set δ := p.2 / p.1 - (c₀ : ℂ) with hδdef
  set ε : Fin (T.eventCount + 1) → ℂ := fun j =>
    if ν j = 0 then 0 else δ * ((T.cost j).2 : ℂ) / (ν j : ℂ) with hε
  have hεb : ∀ j, |(ε j).im| ≤ κ * (p.1.re / ‖p.1‖) ∧ |(ε j).re| ≤ κ := by
    intro j
    simp only [hε]
    split_ifs with h0
    · simp only [Complex.zero_im, Complex.zero_re, abs_zero]
      exact ⟨mul_nonneg hκ.le hρ, hκ.le⟩
    · have hνpos : 0 < ν j := lt_of_le_of_ne (hν0 j) (Ne.symm h0)
      have hbound : |((T.cost j).2 : ℝ) / ν j| ≤ K₀ := by
        rw [abs_div, abs_of_pos hνpos, div_le_iff₀ hνpos]
        exact hslope T j
      have e2 : δ * ((T.cost j).2 : ℂ) / (ν j : ℂ) =
          δ * ((((T.cost j).2 : ℝ) / ν j : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e2]
      obtain ⟨hA, hB⟩ := mixed_mul_ofReal_part_bounds δ hbound
      have h2K : 2 * δ₀ * K₀ ≤ κ := by nlinarith [hKδ, hδ₀pos]
      have hImκ : |δ.im| * K₀ ≤ κ * (p.1.re / ‖p.1‖) := by
        calc |δ.im| * K₀ ≤ (2 * δ₀ * (p.1.re / ‖p.1‖)) * K₀ := mul_le_mul_of_nonneg_right hIm hK₀
          _ = (2 * δ₀ * K₀) * (p.1.re / ‖p.1‖) := by ring
          _ ≤ κ * (p.1.re / ‖p.1‖) := mul_le_mul_of_nonneg_right h2K hρ
      have hReκ : |δ.re| * K₀ ≤ κ := by
        calc |δ.re| * K₀ ≤ δ₀ * K₀ := mul_le_mul_of_nonneg_right hRe hK₀
          _ ≤ κ := by nlinarith [mul_nonneg hδ₀pos.le hK₀]
      exact ⟨hA.trans hImκ, hB.trans hReκ⟩
  have hcost : mixedExactCosts T.cost p.1 p.2 = fun j => (ν j : ℂ) * (1 + ε j) := by
    funext j
    simp only [mixedExactCosts, hε, hν, mixedMainCost]
    split_ifs with h0
    · have hB : ((T.cost j).2 : ℝ) = 0 := by
        have := hslope T j
        simp only [mixedMainCost] at this
        rw [h0, mul_zero] at this
        exact abs_nonpos_iff.mp this
      have hA : ((T.cost j).1 : ℝ) = 0 := by
        rw [hB, mul_zero, add_zero] at h0; exact h0
      have hB' : ((T.cost j).2 : ℂ) = 0 := by exact_mod_cast hB
      have hA' : ((T.cost j).1 : ℂ) = 0 := by exact_mod_cast hA
      rw [hA', hB', h0]; push_cast; ring
    · have h0' : ((((T.cost j).1 : ℝ) + c₀ * ((T.cost j).2 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [hδdef]
      field_simp
      push_cast
      ring
  rw [hcost]
  exact hG T.eventCount ν ε p.1 hν0 hpair hεb ((le_max_left _ _).trans hT.le) hsec

end Hilbert16.MixedLayers
