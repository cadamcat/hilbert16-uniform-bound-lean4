import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterDisk
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterTaylor
/-! # Uniform Taylor series on detuning-dependent cluster disks -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- At fixed main charge the Taylor disk shrinks at most inversely with the detuning
bound. Its coefficient majorant grows exponentially in that bound, with one fixed
factor per tree event. -/
theorem exists_cluster_series {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ τ B A : ℝ, 0 < τ ∧ 1 ≤ B ∧ 0 ≤ A ∧
      ∀ Hb : ℝ, 1 ≤ Hb → ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
        ∀ H : ℂ, ‖H‖ < Hb →
          (∀ s : ℂ, ‖s‖ < 2 * (τ / Hb) →
            HasSum (fun q => mixedClusterCoefficient T.cost c₀ ν q H * s ^ q)
              (mixedReducedCluster T.cost c₀ ν (s, H))) ∧
          ∀ q : ℕ, ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
            B * Hb * Real.exp (B * Hb) *
              (A * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
                (T.eventCount.factorial : ℝ))) / (τ / Hb) ^ q := by
  obtain ⟨τ, B, A, hτ, hB, hA, hdisk⟩ := exists_cluster_disk hc₀ hrates hfast ν hν
  refine ⟨τ, B, A, hτ, hB, hA, fun Hb hHb T hT H hH => ?_⟩
  have hHbpos : 0 < Hb := by linarith
  have hBpos : 0 < B := by linarith
  have hKpos : 0 < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le zero_lt_one (one_le_mixedContourBase _)
  obtain ⟨hrad, hout⟩ := hdisk Hb hHb T hT
  have ht := cluster_taylor T.cost c₀ ν Hb (τ / Hb) (B * Hb)
    (A * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
      (T.eventCount.factorial : ℝ)))
    hHbpos (div_pos hτ hHbpos) (mul_pos hBpos hHbpos) (by positivity) hrad hout H hH
  exact ⟨ht.2.1, ht.2.2⟩

end Hilbert16.MixedLayers.MixedChargeExpansion
