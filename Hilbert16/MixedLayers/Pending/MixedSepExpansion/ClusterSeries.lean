import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterIdentity
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LaurentSeries
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.PoleRoom
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Uniform reconstruction of a charge cluster by separated Laurent series -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_uniform_cluster_laurent_radius {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (T : OrderedMixedTree S) (R : ℝ) (L H : ℂ),
      ν ∈ mixedMainCharges T.cost c₀ → (L, H) ∈ mixedClusterDomain T.cost c₀ ν R →
      H ≠ 0 → ‖H / L‖ < ρ →
      mixedClusterContribution T.cost c₀ ν R (L, H) =
        ∑ B ∈ (mixedCollisionCluster T.cost c₀ ν).image (fun j => (T.cost j).2),
          Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) *
            ∑ l ∈ Finset.range (mixedSlopeGroup T.cost c₀ ν B).card,
              L ^ l * ∑' e : ℤ, mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e := by
  classical
  obtain ⟨ρ, hρ, hroom⟩ := exists_uniform_poleRoom_radius hc₀ hrates ν hν
  refine ⟨ρ, hρ, ?_⟩
  intro T R L H hνT hdom hH hδ
  rw [cluster_eq_slope_residues T.cost c₀ ν R L H hH hνT hdom]
  apply Finset.sum_congr rfl
  intro B hB
  obtain ⟨j, hj, hjB⟩ := Finset.mem_image.mp hB
  have hgroup : (mixedSlopeGroup T.cost c₀ ν B).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨hj, hjB⟩⟩
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  exact congrArg (fun z : ℂ => L ^ l * z)
    (retainedCoefficient_hasSum T.cost c₀ ν B l (hroom T B hgroup)
      (div_ne_zero hH hdom.1) hδ).tsum_eq.symm

end Hilbert16.MixedLayers.MixedSepExpansion
