import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterSeries
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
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

theorem exists_low_contour_expansion {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ ν ∈ mixedMainChargeSet S c₀, ν < N →
      ∀ (T : OrderedMixedTree S) (L H : ℂ),
        ν ∈ mixedMainCharges T.cost c₀ → L₀ ≤ L.re → H ≠ 0 → ‖H‖ ≤ δ * ‖L‖ →
        mixedClusterContribution T.cost c₀ ν
            (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (L, H) =
          ∑ B ∈ (mixedCollisionCluster T.cost c₀ ν).image (fun j => (T.cost j).2),
            Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) *
              ∑ l ∈ Finset.range (mixedSlopeGroup T.cost c₀ ν B).card,
                L ^ l * ∑' e : ℤ, mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e := by
  classical
  let s := {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}
  have hs : s.Finite := low_main_charges_finite hc₀ hrates N
  letI := hs.fintype
  choose Lν δν hδν hexp using
    (fun ν : s => exists_uniform_contour_expansion hc₀ hrates hfast ν
      (mainCharge_nonneg hc₀.le hrates ν.property.1))
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finite (Set.finite_range δν)
    (by rintro _ ⟨ν, rfl⟩; exact hδν ν)
  refine ⟨∑ ν : s, |Lν ν|, δ, hδ, ?_⟩
  intro ν hν hνN T L H hT hL hH hratio
  let v : s := ⟨ν, hν, hνN⟩
  have hLν : Lν v ≤ ∑ ν : s, |Lν ν| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun ν : s => |Lν ν|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ v))
  exact hexp v T L H hT (hLν.trans hL) hH
    (hratio.trans (mul_le_mul_of_nonneg_right (hδle _ ⟨v, rfl⟩) (norm_nonneg L)))

end Hilbert16.MixedLayers.MixedSepExpansion
