import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:529–538,691–705,737–753`.

Use mixedCollisionCluster_card_le with J.main_pair, and slope-group inclusion. For k<group.card-l, inner.card+k<cluster.card. If nu=0 the cluster card is at most1 and that sum is0; otherwise it is at most2*c. The Laurent selector vanishes when e<-shift, and l>=c makes both finite residue sums empty.
Constants: c=floor(2*nu/fastLower)+1, shift0 at nu0 and2c otherwise; natural subtraction is justified by finite-set inclusions. -/
theorem mixedSmall_residue_orders {S : MixedSpec} (J : MixedSmallCostControl S) : MixedSmallResidueOrders S := by
  have hcluster : ∀ ν : ℝ, 0 ≤ ν → ∀ T : OrderedMixedTree S,
      (mixedCollisionCluster T.cost 0 ν).card ≤ mixedSmallClusterBound S ν := by
    intro ν hν T
    simpa [mixedSmallClusterBound] using
      (mixedCollisionCluster_card_le S.fastLower_positive T (J.main_pair T))
  have hpower : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
      k < (mixedSlopeGroup T.cost 0 ν B).card - l →
      (mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k ≤
        mixedSmallInverseShift S ν := by
    intro ν hν T B l k hk
    let C := mixedCollisionCluster T.cost 0 ν
    let G := mixedSlopeGroup T.cost 0 ν B
    let n := (C \ G).card
    have hsub : G ⊆ C := by
      change (mixedCollisionCluster T.cost 0 ν).filter (fun j => (T.cost j).2 = B) ⊆
        mixedCollisionCluster T.cost 0 ν
      exact Finset.filter_subset _ _
    have hdecomp : n + G.card = C.card := by
      dsimp [n, C, G]
      exact Finset.card_sdiff_add_card_eq_card hsub
    change k < G.card - l at hk
    have hklt : k < G.card := lt_of_lt_of_le hk (Nat.sub_le _ _)
    have hnkle : n + k ≤ C.card := by
      calc
        n + k ≤ n + G.card := Nat.add_le_add_left hklt.le n
        _ = C.card := hdecomp
    by_cases hν0 : ν = 0
    · have hC : C.card ≤ 1 := by
        simpa [C, mixedSmallClusterBound, hν0] using hcluster ν hν T
      have hCeq : C.card = 1 := by omega
      have hn0 : n = 0 := by omega
      have hG : G.card = 1 := by omega
      have hk0 : k = 0 := by omega
      change n + k ≤ mixedSmallInverseShift S ν
      simp only [mixedSmallInverseShift, if_pos hν0, hn0, hk0]
      omega
    · have hC := hcluster ν hν T
      have hC' : C.card ≤ mixedSmallClusterBound S ν := by exact hC
      have hbound : n + k ≤ mixedSmallClusterBound S ν := hnkle.trans hC'
      have hshift : mixedSmallInverseShift S ν = 2 * mixedSmallClusterBound S ν := by
        simp [mixedSmallInverseShift, hν0]
      change n + k ≤ mixedSmallInverseShift S ν
      rw [hshift]
      exact hbound.trans (by omega)
  refine ⟨hcluster, hpower, ?_, ?_⟩
  · intro ν hν T B l e he
    unfold mixedSeparatedCoefficient
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
    have hp := hpower ν hν T B l k hk'
    have hcast :
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card : ℤ) +
            (k : ℤ) ≤ (mixedSmallInverseShift S ν : ℤ) := by
      exact_mod_cast hp
    have hsel : ¬ 0 ≤ e +
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card : ℤ) + k := by
      omega
    simp [hsel]
  · intro ν hν T B l hl
    have hG : (mixedSlopeGroup T.cost 0 ν B).card ≤ mixedSmallClusterBound S ν := by
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hcluster ν hν T)
    have hrange : (mixedSlopeGroup T.cost 0 ν B).card - l = 0 := by omega
    constructor
    · intro e
      simp [mixedSeparatedCoefficient, hrange]
    · simp [mixedSmallRetainedCoefficient, hrange]

end Hilbert16.MixedLayers
