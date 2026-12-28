import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterSeries
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # Uniform room for the circles enclosing a fixed charge -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_uniform_cluster_domain {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ (T : OrderedMixedTree S) (L H : ℂ),
      L₀ ≤ L.re → ‖H‖ ≤ δ * ‖L‖ →
      (L, H) ∈ mixedClusterDomain T.cost c₀ ν
        (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) := by
  obtain ⟨K₀, hK₀, hslope⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  have hfinite := mixedCost_finite hc₀ hrates (2 * ν + 1)
  obtain ⟨g, hg, hgap⟩ := exists_pos_le_of_finite
    ((hfinite.image fun p : ℚ × ℚ => |((p.1 : ℝ) + c₀ * (p.2 : ℝ)) - ν|).inter_of_left (Ioi 0))
    (fun x hx => hx.2)
  let cJ : ℕ := ⌊2 * ν / S.fastLower⌋₊ + 1
  let D₀ : ℝ := 2 * ν + 2 + cJ * ν
  have hcν : (0 : ℝ) ≤ cJ * ν := by positivity
  have hD₀ : 1 ≤ D₀ := by dsimp [D₀]; linarith
  let δ := min 1 g / (8 * (K₀ + 1) * D₀)
  have hδ : 0 < δ := div_pos (lt_min one_pos hg) (by positivity)
  have hδD : (K₀ + 1) * δ * D₀ = min 1 g / 8 := by dsimp [δ]; field_simp
  have hsmall : ∀ Y : ℝ, 0 ≤ Y → Y ≤ D₀ → K₀ * δ * Y ≤ min 1 g / 8 := by
    intro Y hY hYD
    calc K₀ * δ * Y ≤ (K₀ + 1) * δ * Y := by nlinarith
      _ ≤ (K₀ + 1) * δ * D₀ := mul_le_mul_of_nonneg_left hYD (by positivity)
      _ = _ := hδD
  have hδK : K₀ * δ ≤ 1 / 8 := by
    have := hsmall 1 zero_le_one hD₀
    linarith [min_le_left (1 : ℝ) g]
  have hδJ : (cJ : ℝ) * (K₀ * ν * δ) ≤ min 1 g / 8 := by
    have := hsmall (cJ * ν) hcν (by dsimp [D₀]; linarith)
    nlinarith
  have hδlow : K₀ * δ * (2 * ν + 1) ≤ min 1 g / 8 :=
    hsmall _ (by positivity) (by dsimp [D₀]; linarith)
  refine ⟨max 8 (8 / g), δ, hδ, ?_⟩
  intro T L H hL hH
  have hre : 8 ≤ L.re := (le_max_left _ _).trans hL
  have hreg : 8 / g ≤ L.re := (le_max_right _ _).trans hL
  have hL0 : L ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre; linarith
  have hnL : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  have hreL : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hinvL : 1 / ‖L‖ ≤ min 1 g / 8 := by
    rw [div_le_iff₀ hnL]
    rcases le_total 1 g with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]
      rw [div_le_iff₀ hg] at hreg
      nlinarith
  let J := mixedCollisionCluster T.cost c₀ ν
  let R := 1 + ∑ j ∈ J, ‖((T.cost j).2 : ℂ)‖ * ‖H‖
  have hJcard : J.card ≤ cJ :=
    mixedCollisionCluster_card_le S.fastLower_positive T
      (fun j j' => mixedMainCost_pair_lower hrates hfast hc₀.le T j j')
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hRup : R / ‖L‖ ≤ min 1 g / 4 := by
    have hsum : ∑ j ∈ J, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤
        ∑ _j ∈ J, (K₀ * ν) * (δ * ‖L‖) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjν : mixedMainCost T.cost c₀ j = ν := by simpa [J, mixedCollisionCluster] using hj
      have hB : ‖((T.cost j).2 : ℂ)‖ ≤ K₀ * ν := by
        simpa only [Complex.norm_ratCast, hjν] using hslope T j
      exact mul_le_mul hB hH (norm_nonneg _) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hsum' : (∑ j ∈ J, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) / ‖L‖ ≤
        (cJ : ℝ) * (K₀ * ν * δ) := by
      rw [div_le_iff₀ hnL]
      calc _ ≤ (J.card : ℝ) * ((K₀ * ν) * (δ * ‖L‖)) := hsum
        _ ≤ (cJ : ℝ) * ((K₀ * ν) * (δ * ‖L‖)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJcard) (by positivity)
        _ = _ := by ring
    dsimp [R]
    rw [add_div]
    linarith
  refine ⟨hL0, hRpos, ?_⟩
  intro j
  by_cases hjν : mixedMainCost T.cost c₀ j = ν
  · rw [if_pos hjν, norm_mul]
    have hj : j ∈ J := by simpa [J, mixedCollisionCluster] using hjν
    have hle := Finset.single_le_sum
      (f := fun j => ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (fun j _ => by positivity) hj
    change _ < R
    dsimp [R]
    linarith
  · rw [if_neg hjν]
    let β : ℂ := ((T.cost j).2 : ℂ) * H / L
    have hmain0 : 0 ≤ mixedMainCost T.cost c₀ j :=
      mixedMainCharge_nonneg hrates hc₀.le T (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hβ : ‖β‖ ≤ K₀ * δ * mixedMainCost T.cost c₀ j := by
      dsimp [β]
      rw [norm_div, norm_mul, div_le_iff₀ hnL]
      calc _ ≤ (K₀ * mixedMainCost T.cost c₀ j) * (δ * ‖L‖) :=
          mul_le_mul (by simpa only [Complex.norm_ratCast] using hslope T j) hH
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hlower := norm_sub_norm_le ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) (-β)
    rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs] at hlower
    have hout : R / ‖L‖ < ‖((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + β‖ := by
      by_cases hlow : mixedMainCost T.cost c₀ j ≤ 2 * ν + 1
      · have hg' : g ≤ |mixedMainCost T.cost c₀ j - ν| := by
          apply hgap
          exact ⟨⟨T.cost j, ⟨T, j, rfl, hlow⟩, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr hjν)⟩
        have hβlow : ‖β‖ ≤ min 1 g / 8 :=
          hβ.trans ((mul_le_mul_of_nonneg_left hlow (by positivity)).trans hδlow)
        linarith [min_le_right (1 : ℝ) g]
      · have hlarge : 2 * ν + 1 < mixedMainCost T.cost c₀ j := lt_of_not_ge hlow
        have hd : mixedMainCost T.cost c₀ j / 2 + 1 / 2 ≤
            |mixedMainCost T.cost c₀ j - ν| := by
          rw [abs_of_pos (by linarith)]
          linarith
        have hβlarge : ‖β‖ ≤ mixedMainCost T.cost c₀ j / 8 := by
          calc _ ≤ K₀ * δ * mixedMainCost T.cost c₀ j := hβ
            _ ≤ (1 / 8) * mixedMainCost T.cost c₀ j := mul_le_mul_of_nonneg_right hδK hmain0
            _ = _ := by ring
        linarith [min_le_left (1 : ℝ) g]
    have heq : (((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) * L + ((T.cost j).2 : ℂ) * H) / L =
        ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + β := by
      dsimp [β]
      rw [add_div, mul_div_cancel_right₀ _ hL0]
    rw [← heq, norm_div] at hout
    exact (div_lt_div_iff_of_pos_right hnL).mp hout

end Hilbert16.MixedLayers.MixedSepExpansion
