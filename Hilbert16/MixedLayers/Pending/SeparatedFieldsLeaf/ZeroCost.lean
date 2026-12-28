import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedRecipe
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev coefficient_bounds := @(existing% Hilbert16.MixedLayers.sep_separatedCoefficient_bounds from Hilbert16.MixedLayers.Pending.MixedSepRooms)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem zero_gap_slope (X : MixedSeparatedChart G c₀ word A) (T : OrderedMixedTree S)
    (j : Fin (T.eventCount + 1)) (hj : mixedMainCost T.cost c₀ j = 0) : (T.cost j).2 = 0 := by
  obtain ⟨K₀, _, hK₀⟩ := exists_mixedSlopeCost_bound X.ratio_pos (rates_pos X)
  have ha : |((T.cost j).2 : ℝ)| ≤ 0 := by simpa only [hj, mul_zero] using hK₀ T j
  have hz : ((T.cost j).2 : ℝ) = 0 := abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))
  exact_mod_cast hz

theorem zero_cluster_card (X : MixedSeparatedChart G c₀ word A) (T : OrderedMixedTree S) :
    (mixedCollisionCluster T.cost c₀ 0).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj j' hj'
  have hj0 : mixedMainCost T.cost c₀ j = 0 := by simpa [mixedCollisionCluster] using hj
  have hj'0 : mixedMainCost T.cost c₀ j' = 0 := by simpa [mixedCollisionCluster] using hj'
  have hpair := mixedMainCost_pair_lower (rates_pos X) (fast_rates X) X.ratio_pos.le T j j'
  rw [hj0, hj'0, zero_add] at hpair
  have hab : |(j : ℝ) - (j' : ℝ)| = 0 := by
    have hnonneg := abs_nonneg ((j : ℝ) - (j' : ℝ))
    nlinarith [S.fastLower_positive]
  have heq : (j : ℝ) = (j' : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hab)
  apply Fin.ext
  exact_mod_cast heq

theorem zero_coefficient_shape (X : MixedSeparatedChart G c₀ word A) (T : OrderedMixedTree S)
    (B : ℚ) (l : ℕ) (e : ℤ) (hne : mixedSeparatedCoefficient T.cost c₀ 0 B l e ≠ 0) :
    B = 0 ∧ l = 0 ∧ 0 ≤ e := by
  classical
  have hb := coefficient_bounds T.cost c₀ 0 B l e hne
  have hc := zero_cluster_card X T
  have hcard : (mixedCollisionCluster T.cost c₀ 0).card = 1 := by omega
  have hl : l = 0 := by omega
  have hB : B = 0 := by
    obtain ⟨j, hj, hjB⟩ := hb.2.2
    have hj0 : mixedMainCost T.cost c₀ j = 0 := by simpa [mixedCollisionCluster] using hj
    exact hjB.symm.trans (zero_gap_slope X T j hj0)
  refine ⟨hB, hl, ?_⟩
  subst B
  subst l
  have hs : mixedSlopeGroup T.cost c₀ 0 0 = mixedCollisionCluster T.cost c₀ 0 := by
    ext j
    simp only [mixedSlopeGroup, Finset.mem_filter]
    constructor
    · exact And.left
    · intro hj
      refine ⟨hj, ?_⟩
      exact zero_gap_slope X T j (by simpa [mixedCollisionCluster] using hj)
  by_contra he
  apply hne
  simp [mixedSeparatedCoefficient, hs, hcard, he]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
