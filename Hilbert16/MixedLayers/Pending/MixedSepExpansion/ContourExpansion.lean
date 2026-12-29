import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterDomain
/-! # Separated reconstruction on the prescribed low-charge contours -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem low_tree_charges_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (N : ℝ) :
    {ν | ν ∈ mixedTreeChargeSet S c₀ ∧ ν < N}.Finite := by
  apply ((mixedCost_finite hc₀ hrates N).image
    (fun p : ℚ × ℚ => (p.1 : ℝ) + c₀ * (p.2 : ℝ))).subset
  rintro ν ⟨⟨T, hT⟩, hνN⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hT
  exact ⟨T.cost j, ⟨T, j, rfl, hj ▸ hνN.le⟩, hj⟩

theorem low_main_charges_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (N : ℝ) :
    {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}.Finite := by
  apply (((low_tree_charges_finite hc₀ hrates N).union (Set.finite_singleton 0)).union
    (Set.finite_singleton c₀)).subset
  rintro ν ⟨hν, hN⟩
  rcases hν with hT | rfl | rfl
  · exact Or.inl (Or.inl ⟨hT, hN⟩)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

theorem exists_uniform_contour_expansion {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ (T : OrderedMixedTree S) (L H : ℂ),
      ν ∈ mixedMainCharges T.cost c₀ → L₀ ≤ L.re → H ≠ 0 → ‖H‖ ≤ δ * ‖L‖ →
      mixedClusterContribution T.cost c₀ ν
          (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (L, H) =
        ∑ B ∈ (mixedCollisionCluster T.cost c₀ ν).image (fun j => (T.cost j).2),
          Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) *
            ∑ l ∈ Finset.range (mixedSlopeGroup T.cost c₀ ν B).card,
              L ^ l * ∑' e : ℤ, mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e := by
  obtain ⟨L₀, δ₀, hδ₀, hdom⟩ := exists_uniform_cluster_domain hc₀ hrates hfast ν hν
  obtain ⟨ρ, hρ, hseries⟩ := exists_uniform_cluster_laurent_radius hc₀ hrates ν hν
  refine ⟨L₀, min δ₀ (ρ / 2), lt_min hδ₀ (by positivity), ?_⟩
  intro T L H hT hL hH hratio
  have hdom' := hdom T L H hL
    (hratio.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
  have hδ : ‖H / L‖ < ρ := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hdom'.1)]
    have hsmall := hratio.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg L))
    nlinarith [mul_pos hρ (norm_pos_iff.mpr hdom'.1)]
  exact hseries T _ L H hT hdom' hH hδ

end Hilbert16.MixedLayers.MixedSepExpansion
