import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.CoefficientSums
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ContourExpansion
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeConvergence
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.UniformSeries
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # The full residue array as a sum of analytic charge clusters -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def weightedClusterTerm {S : MixedSpec} (T : OrderedMixedTree S) (c₀ ν : ℝ)
    (x : MixedCoefficientPoint S) (L H : ℂ) : ℂ := by
  classical
  exact if ν ∈ mixedMainCharges T.cost c₀ then T.weight x *
    mixedClusterContribution T.cost c₀ ν
      (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (L, H) else 0

theorem residue_sum_eq_uniform {S : MixedSpec} (c₀ ν : ℝ) (Bs : Finset ℚ) (c : ℕ)
    (x : MixedCoefficientPoint S) (L H : ℂ)
    (hsupp : ∀ (T : OrderedMixedTree S) B l e,
      mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 → B ∈ Bs ∧ l < c)
    (hs : Summable (fun p : ℚ × ℕ × ℤ => ‖residueIndexTerm c₀ ν x L H p‖)) :
    (∑' p : ℚ × ℕ × ℤ, residueIndexTerm c₀ ν x L H p) =
      ∑ B ∈ Bs, ∑ l ∈ Finset.range c, chargeSlopeSeries c₀ ν B l x L H := by
  classical
  have hs' := hs.of_norm
  have hnotB (B : ℚ) (hB : B ∉ Bs) :
      (∑' l : ℕ, ∑' e : ℤ, residueIndexTerm c₀ ν x L H (B, l, e)) = 0 := by
    simp only [residueIndexTerm,
      treeSeparatedSum_zero_of_outside c₀ ν Bs c hsupp B _ _ x (Or.inl hB), zero_mul, tsum_zero]
  have hnotl (B : ℚ) (l : ℕ) (hl : l ∉ Finset.range c) :
      (∑' e : ℤ, residueIndexTerm c₀ ν x L H (B, l, e)) = 0 := by
    have hl' : c ≤ l := le_of_not_gt (by simpa only [Finset.mem_range] using hl)
    simp only [residueIndexTerm,
      treeSeparatedSum_zero_of_outside c₀ ν Bs c hsupp B l _ x (Or.inr hl'), zero_mul, tsum_zero]
  calc
    _ = ∑' B : ℚ, ∑' p : ℕ × ℤ, residueIndexTerm c₀ ν x L H (B, p) := hs'.tsum_prod
    _ = ∑' B : ℚ, ∑' l : ℕ, ∑' e : ℤ, residueIndexTerm c₀ ν x L H (B, l, e) :=
      tsum_congr (fun B => (hs'.prod_factor B).tsum_prod)
    _ = ∑ B ∈ Bs, ∑' l : ℕ, ∑' e : ℤ, residueIndexTerm c₀ ν x L H (B, l, e) :=
      tsum_eq_sum hnotB
    _ = ∑ B ∈ Bs, ∑ l ∈ Finset.range c, ∑' e : ℤ, residueIndexTerm c₀ ν x L H (B, l, e) := by
      apply Finset.sum_congr rfl
      intro B _
      exact tsum_eq_sum (hnotl B)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro l _
      unfold residueIndexTerm chargeSlopeSeries
      rw [← tsum_mul_left]
      apply tsum_congr
      intro e
      ring

theorem exists_cluster_sum_identity {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ x ∈ mixedCoefficientBox S
      (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius), ∀ (L H : ℂ),
      L₀ ≤ L.re → H ≠ 0 → ‖H‖ ≤ δ * ‖L‖ →
        (∑' p : ℚ × ℕ × ℤ, residueIndexTerm c₀ ν x L H p) =
          (∑' T : OrderedMixedTree S, weightedClusterTerm T c₀ ν x L H) ∧
        Summable (fun T : OrderedMixedTree S => weightedClusterTerm T c₀ ν x L H) := by
  classical
  obtain ⟨L₀, δ₀, hδ₀, hcontour⟩ := exists_uniform_contour_expansion hc₀ hrates hfast ν hν
  obtain ⟨ρ₁, hρ₁, hres⟩ := exists_residue_index_radius G hc₀ hrates hfast ν hν
  obtain ⟨ρ₂, hρ₂, htree⟩ := exists_normal_laurent_radius G hc₀ hrates hfast ν hν
  obtain ⟨Bs, hBs, hcard, hsupp⟩ := exists_uniform_charge_support hc₀ hrates hfast ν
  let c := ⌊2 * ν / S.fastLower⌋₊ + 1
  refine ⟨max L₀ 1, min δ₀ (min ρ₁ ρ₂ / 2), lt_min hδ₀ (by positivity), ?_⟩
  intro x hx L H hL hH hsmall
  have hL1 : 1 ≤ L.re := (le_max_right _ _).trans hL
  have hLne : L ≠ 0 := by intro h; rw [h, Complex.zero_re] at hL1; linarith
  have hz : H / L ≠ 0 := div_ne_zero hH hLne
  have hratio : ‖H / L‖ < min ρ₁ ρ₂ := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hLne)]
    have hle := hsmall.trans
      (mul_le_mul_of_nonneg_right (min_le_right δ₀ (min ρ₁ ρ₂ / 2)) (norm_nonneg L))
    nlinarith [mul_pos (lt_min hρ₁ hρ₂) (norm_pos_iff.mpr hLne)]
  have hsres := hres x hx L H hz (hratio.trans_le (min_le_left _ _))
  have hstree := fun B l => htree B l x hx (H / L) hz (hratio.trans_le (min_le_right _ _))
  have heach (T : OrderedMixedTree S) :
      (if ν ∈ mixedMainCharges T.cost c₀ then T.weight x *
        (∑ B ∈ Bs, ∑ l ∈ Finset.range c, treeSlopeSeries T c₀ ν B l L H) else 0) =
      weightedClusterTerm T c₀ ν x L H := by
    unfold weightedClusterTerm
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · simp only [if_pos hT]
      apply congrArg (fun z : ℂ => T.weight x * z)
      have hcl := hcontour T L H hT ((le_max_left _ _).trans hL) hH
        (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg L)))
      exact (hcl.trans (cluster_series_eq_uniform T c₀ ν Bs c L H (hBs T) (hcard T))).symm
    · simp only [if_neg hT]
  constructor
  · rw [residue_sum_eq_uniform c₀ ν Bs c x L H hsupp hsres,
      uniformChargeSeries_eq_tree_sum c₀ ν Bs c x L H hstree]
    exact tsum_congr heach
  · exact (uniform_tree_series_summable c₀ ν Bs c x L H hstree).congr heach

end Hilbert16.MixedLayers.MixedSepExpansion
