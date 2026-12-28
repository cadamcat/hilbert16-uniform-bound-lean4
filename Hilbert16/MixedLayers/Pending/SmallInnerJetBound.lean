import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–538,546–565`.

The already-proved collision-cluster cardinal lemma with J.main_pair bounds the inner list length by c=floor(2ν/fastLower)+1. Choose one slope-group index. Every other slope has separation>=1/D by J.slope_gap, so each unit-ratio inverse has norm<=D. Rewrite with hjet and bound with hnorm; product<=max(1,D)^c and the inverse sum<=cD. Constants: k<=c; inner prefactor max(1,D)^c*max(1,cD)^c; hjet and hnorm are explicit inputs, not pending proof dependencies. -/
theorem mixedSmall_inner_jet_bound {S : MixedSpec} (J : MixedSmallCostControl S)
    (hjet : ∀ (r : ℕ) (U : Finset (Fin (r + 1))) (d : Fin (r + 1) → ℂ),
      (∀ j ∈ U, d j ≠ 0) → ∀ k : ℕ, reciprocalProductJet U d k =
        iteratedDeriv k (fun w : ℂ => ∏ j ∈ U, (w + d j)⁻¹) 0 / (k.factorial : ℂ))
    (hnorm : ∀ (r : ℕ) (U : Finset (Fin (r + 1))) (d : Fin (r + 1) → ℂ) (k : ℕ),
      ‖reciprocalProductJet U d k‖ ≤ (∏ j ∈ U, ‖(d j)⁻¹‖) * (∑ j ∈ U, ‖(d j)⁻¹‖) ^ k)
    (ν : ℝ) (hν : 0 ≤ ν) (T : OrderedMixedTree S) (B : ℚ)
    (hg : (mixedSlopeGroup T.cost 0 ν B).Nonempty) (k : ℕ) (hk : k ≤ mixedSmallClusterBound S ν) :
    ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ ≤
      mixedSmallInnerPrefactor S ν := by
  classical
  let U : Finset (Fin (T.eventCount + 1)) :=
    mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B
  let d : Fin (T.eventCount + 1) → ℂ := fun j => (((T.cost j).2 - B : ℚ) : ℂ)
  let D : ℝ := (mixedRateDenominator S : ℝ)
  let c : ℕ := mixedSmallClusterBound S ν
  have hDpos : 0 < D := by
    dsimp [D]
    exact_mod_cast J.denominator_positive
  have hcluster : (mixedCollisionCluster T.cost 0 ν).card ≤ c := by
    simpa [c, mixedSmallClusterBound] using
      (mixedCollisionCluster_card_le S.fastLower_positive T (J.main_pair T))
  have hUsub : U ⊆ mixedCollisionCluster T.cost 0 ν := by
    intro j hj
    exact (Finset.mem_sdiff.mp hj).1
  have hUcard : U.card ≤ c := by
    exact (Finset.card_le_card hUsub).trans hcluster
  obtain ⟨j₀, hj₀⟩ := hg
  have hj₀G := Finset.mem_filter.mp hj₀
  have hB : (T.cost j₀).2 = B := hj₀G.2
  have hd : ∀ j ∈ U, d j ≠ 0 := by
    intro j hj
    have hjC := (Finset.mem_sdiff.mp hj).1
    have hjnotG := (Finset.mem_sdiff.mp hj).2
    have hjneB : (T.cost j).2 ≠ B := by
      intro h
      apply hjnotG
      exact Finset.mem_filter.mpr ⟨hjC, h⟩
    have hjne0 : (T.cost j).2 - B ≠ 0 := sub_ne_zero.mpr hjneB
    dsimp [d]
    exact_mod_cast hjne0
  have hfun : mixedInnerFactor T.cost 0 ν B =
      (fun w : ℂ => ∏ j ∈ U, (w + d j)⁻¹) := by
    funext w
    simp [mixedInnerFactor, U, d]
  have hderiv :
      iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ) =
        reciprocalProductJet U d k := by
    rw [hfun]
    exact (hjet T.eventCount U d hd k).symm
  have hinv : ∀ j ∈ U, ‖(d j)⁻¹‖ ≤ D := by
    intro j hj
    have hjC := (Finset.mem_sdiff.mp hj).1
    have hjnotG := (Finset.mem_sdiff.mp hj).2
    have hjneB : (T.cost j).2 ≠ B := by
      intro h
      apply hjnotG
      exact Finset.mem_filter.mpr ⟨hjC, h⟩
    have hjne : (T.cost j).2 ≠ (T.cost j₀).2 := by
      simpa [hB] using hjneB
    have hgap := J.slope_gap T j j₀ hjne
    rw [hB] at hgap
    have hnormd : ‖d j‖ = |((T.cost j).2 : ℝ) - (B : ℝ)| := by
      dsimp [d]
      rw [Complex.norm_ratCast]
      push_cast
      rfl
    have hlow : (1 / D) ≤ ‖d j‖ := by
      rw [hnormd]
      exact hgap
    calc
      ‖(d j)⁻¹‖ ≤ 1 / (1 / D) := norm_inv_le_of_le (by positivity) hlow
      _ = D := by field_simp [ne_of_gt hDpos]
  have hprod :
      (∏ j ∈ U, ‖(d j)⁻¹‖) ≤ (max 1 D) ^ c := by
    calc
      (∏ j ∈ U, ‖(d j)⁻¹‖) ≤ ∏ j ∈ U, max 1 D :=
        Finset.prod_le_prod₀ (fun j hj => norm_nonneg _) fun j hj =>
          (hinv j hj).trans (le_max_right 1 D)
      _ = (max 1 D) ^ U.card := by simp
      _ ≤ (max 1 D) ^ c := pow_le_pow_right₀ (le_max_left 1 D) hUcard
  have hsum :
      (∑ j ∈ U, ‖(d j)⁻¹‖) ≤ (c : ℝ) * D := by
    calc
      (∑ j ∈ U, ‖(d j)⁻¹‖) ≤ ∑ j ∈ U, D :=
        Finset.sum_le_sum (fun j hj => hinv j hj)
      _ = (U.card : ℝ) * D := by simp
      _ ≤ (c : ℝ) * D := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hUcard) (le_of_lt hDpos)
  have hsumPow :
      (∑ j ∈ U, ‖(d j)⁻¹‖) ^ k ≤ (max 1 ((c : ℝ) * D)) ^ c := by
    calc
      (∑ j ∈ U, ‖(d j)⁻¹‖) ^ k ≤ (max 1 ((c : ℝ) * D)) ^ k := by
        exact pow_le_pow_left₀ (by positivity)
          (hsum.trans (le_max_right 1 ((c : ℝ) * D))) k
      _ ≤ (max 1 ((c : ℝ) * D)) ^ c :=
        pow_le_pow_right₀ (le_max_left 1 ((c : ℝ) * D)) hk
  calc
    ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ =
        ‖reciprocalProductJet U d k‖ := by rw [hderiv]
    _ ≤ (∏ j ∈ U, ‖(d j)⁻¹‖) * (∑ j ∈ U, ‖(d j)⁻¹‖) ^ k := hnorm T.eventCount U d k
    _ ≤ (max 1 D) ^ c * (max 1 ((c : ℝ) * D)) ^ c := by
      exact mul_le_mul hprod hsumPow (by positivity) (by positivity)
    _ = mixedSmallInnerPrefactor S ν := by
      simp [mixedSmallInnerPrefactor, D, c]

end Hilbert16.MixedLayers
