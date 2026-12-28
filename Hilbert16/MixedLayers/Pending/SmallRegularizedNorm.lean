import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–565,737–746`.

Use norm_sum_le, norm_mul and norm_pow. Every h power has norm<=1 when norm(h)<=1. The number of terms is group.card-l<=cluster.card<=c, and each component has the supplied nonnegative bound. Empty sums are included.
Constants: exact regularized prefactor c*componentPrefactor and the same event base/factorial gain. -/
theorem mixedSmall_regularized_norm_bound {S : MixedSpec} (O : MixedSmallResidueOrders S) (ν : ℝ) (hν : 0 ≤ ν)
    (T : OrderedMixedTree S) (B : ℚ) (l : ℕ) (h : ℂ) (hh : ‖h‖ ≤ 1)
    (hP : 0 ≤ mixedSmallComponentPrefactor S ν)
    (hcomp : ∀ k, k < (mixedSlopeGroup T.cost 0 ν B).card - l →
      ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ mixedSmallComponentPrefactor S ν *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) :
    ‖mixedSmallRegularized S ν T B l h‖ ≤ mixedSmallRegularizedBound S ν T := by
  let n := (mixedSlopeGroup T.cost 0 ν B).card - l
  let F := mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)
  let A := mixedSmallComponentPrefactor S ν * F
  have hbase : 0 ≤ mixedSmallResidueBase S := by
    unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
    positivity
  have hF : 0 ≤ F := by
    dsimp [F]
    exact div_nonneg (pow_nonneg hbase _) (by positivity)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg hP hF
  have hsub : mixedSlopeGroup T.cost 0 ν B ⊆ mixedCollisionCluster T.cost 0 ν := by
    change (mixedCollisionCluster T.cost 0 ν).filter (fun j => (T.cost j).2 = B) ⊆ _
    exact Finset.filter_subset _ _
  have hcount : n ≤ mixedSmallClusterBound S ν := by
    dsimp [n]
    exact (Nat.sub_le _ _).trans
      ((Finset.card_le_card hsub).trans (O.cluster_card ν hν T))
  have hterm : ∀ k ∈ Finset.range n,
      ‖h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ A := by
    intro k hk
    have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
    have hpow : ‖h ^ (mixedSmallInverseShift S ν -
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k))‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg h) hh
    calc
      _ = ‖h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k))‖ *
          ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ := norm_mul _ _
      _ ≤ 1 * A := mul_le_mul hpow (hcomp k hk') (norm_nonneg _) (by norm_num)
      _ = A := one_mul A
  unfold mixedSmallRegularized
  calc
    ‖∑ k ∈ Finset.range n,
        h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h‖
        ≤ ∑ k ∈ Finset.range n,
          ‖h ^ (mixedSmallInverseShift S ν -
            ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
            mixedSmallResidueComponent T.cost 0 ν B l k h‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, A := Finset.sum_le_sum fun k hk => hterm k hk
    _ = (n : ℝ) * A := by simp [Finset.sum_const, Finset.card_range]
    _ ≤ (mixedSmallClusterBound S ν : ℝ) * A :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hA
    _ = mixedSmallRegularizedBound S ν T := by
      simp [mixedSmallRegularizedBound, A, F]

end Hilbert16.MixedLayers
