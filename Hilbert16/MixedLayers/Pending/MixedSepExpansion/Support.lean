import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Finite slope and power support at a fixed main charge -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem coefficient_eq_zero_of_card_le {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (B : ℚ) (l : ℕ) (e : ℤ) (hl : (mixedSlopeGroup cost c₀ ν B).card ≤ l) :
    mixedSeparatedCoefficient cost c₀ ν B l e = 0 := by
  simp [mixedSeparatedCoefficient, Nat.sub_eq_zero_of_le hl]

theorem coefficient_eq_zero_of_slopeGroup_empty {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (B : ℚ) (l : ℕ) (e : ℤ) (hB : ¬(mixedSlopeGroup cost c₀ ν B).Nonempty) :
    mixedSeparatedCoefficient cost c₀ ν B l e = 0 := by
  apply coefficient_eq_zero_of_card_le
  rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
  exact Nat.zero_le _

theorem coefficient_eq_zero_below_cluster {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (B : ℚ) (l : ℕ) (e : ℤ)
    (he : e < (l : ℤ) + 1 - (mixedCollisionCluster cost c₀ ν).card) :
    mixedSeparatedCoefficient cost c₀ ν B l e = 0 := by
  classical
  have hsub : mixedSlopeGroup cost c₀ ν B ⊆ mixedCollisionCluster cost c₀ ν :=
    Finset.filter_subset _ _
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  unfold mixedSeparatedCoefficient
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hneg : ¬0 ≤ e + ((mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card : ℤ) + k := by
    omega
  rw [if_neg hneg]

theorem slope_support_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (ν : ℝ) :
    {B : ℚ | ∃ T : OrderedMixedTree S, (mixedSlopeGroup T.cost c₀ ν B).Nonempty}.Finite := by
  apply ((mixedCost_finite hc₀ hrates ν).image Prod.snd).subset
  rintro B ⟨T, j, hj⟩
  have hjν : mixedMainCost T.cost c₀ j = ν := by
    simpa [mixedCollisionCluster] using (Finset.mem_filter.mp hj).1
  have hjB : (T.cost j).2 = B := (Finset.mem_filter.mp hj).2
  exact ⟨T.cost j, ⟨T, j, rfl, hjν.le⟩, hjB⟩

theorem coefficient_uniform_support {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) :
    ∃ Bs : Finset ℚ, ∀ (T : OrderedMixedTree S) (B : ℚ) (l : ℕ) (e : ℤ),
      mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 →
        B ∈ Bs ∧ l < ⌊2 * ν / S.fastLower⌋₊ + 1 ∧
          (1 : ℤ) - (⌊2 * ν / S.fastLower⌋₊ + 1 : ℕ) ≤ e := by
  classical
  refine ⟨(slope_support_finite hc₀ hrates ν).toFinset, ?_⟩
  intro T B l e hne
  have hB : (mixedSlopeGroup T.cost c₀ ν B).Nonempty := by
    by_contra h
    exact hne (coefficient_eq_zero_of_slopeGroup_empty T.cost c₀ ν B l e h)
  have hcl : (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / S.fastLower⌋₊ + 1 :=
    mixedCollisionCluster_card_le S.fastLower_positive T
      (fun j j' => mixedMainCost_pair_lower hrates hfast hc₀.le T j j')
  have hsub := Finset.card_le_card
    (Finset.filter_subset (fun j => (T.cost j).2 = B) (mixedCollisionCluster T.cost c₀ ν))
  change (mixedSlopeGroup T.cost c₀ ν B).card ≤ (mixedCollisionCluster T.cost c₀ ν).card at hsub
  have hl : l < (mixedSlopeGroup T.cost c₀ ν B).card := by
    by_contra h
    exact hne (coefficient_eq_zero_of_card_le T.cost c₀ ν B l e (le_of_not_gt h))
  have he : (l : ℤ) + 1 - (mixedCollisionCluster T.cost c₀ ν).card ≤ e := by
    by_contra h
    exact hne (coefficient_eq_zero_below_cluster T.cost c₀ ν B l e (lt_of_not_ge h))
  refine ⟨?_, lt_of_lt_of_le hl (hsub.trans hcl), ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨T, hB⟩
  · omega

end Hilbert16.MixedLayers.MixedSepExpansion
