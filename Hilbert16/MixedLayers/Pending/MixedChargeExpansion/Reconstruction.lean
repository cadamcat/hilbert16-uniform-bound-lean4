import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ChargeIdentification
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAggregate
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterSeries
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
/-! # Reconstruction of one charge from the actual cluster integrals -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A tree's contribution to a fixed charge, on the defining cluster circle. -/
def chargeClusterTerm {S : MixedSpec} (c₀ ν : ℝ)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) (T : OrderedMixedTree S) : ℂ := by
  classical
  let H := x.1.2 - (c₀ : ℂ) * x.1.1
  exact if ν ∈ mixedMainCharges T.cost c₀ then
    T.weight x.2 * mixedClusterContribution T.cost c₀ ν
      (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖)
      (x.1.1, H) else 0

/-- A fixed charge has a uniform reconstruction radius proportional to the inverse
detuning bound. The free solution is retained at its own charge. -/
theorem exists_charge_reconstruction {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Hb : ℝ, 1 ≤ Hb →
      ∀ x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
        (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius),
      ∀ L W : ℂ, ‖W - (c₀ : ℂ) * L‖ < Hb → ‖L⁻¹‖ < τ / Hb →
        Summable (chargeClusterTerm c₀ ν ((L, W), x)) ∧
        mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν ((L, W), x) =
          (if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S W x else 0) +
            ∑' T : OrderedMixedTree S, chargeClusterTerm c₀ ν ((L, W), x) T := by
  classical
  obtain ⟨τ, B, A, hτ, hB, hA, hcluster⟩ := exists_cluster_series hc₀ hrates hfast ν hν
  refine ⟨τ, hτ, fun Hb hHb x hx L W hH hs => ?_⟩
  let H : ℂ := W - (c₀ : ℂ) * L
  have hHbpos : 0 < Hb := by linarith
  have hρ : 0 < τ / Hb := div_pos hτ hHbpos
  have hBpos : 0 < B := by linarith
  let M : ℝ := B * Hb * Real.exp (B * Hb) * A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcoeff : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
        M * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) / (τ / Hb) ^ q := by
    intro T hT q
    have h := (hcluster Hb hHb T hT H hH).2 q
    convert h using 1 <;> dsimp [M] <;> ring
  have hseries : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      HasSum (fun q => mixedClusterCoefficient T.cost c₀ ν q H * (L⁻¹) ^ q)
        (mixedReducedCluster T.cost c₀ ν (L⁻¹, H)) := by
    intro T hT
    exact (hcluster Hb hHb T hT H hH).1 L⁻¹ (by linarith)
  have hagg := cluster_aggregate G x hx hc₀.le hrates hfast ν H L hM hρ hs hcoeff hseries
  have hterm : ∀ T : OrderedMixedTree S,
      (if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * Complex.exp (-(ν : ℂ) * L) *
          L ^ ((mixedCollisionCluster T.cost c₀ ν).card - 1) *
            mixedReducedCluster T.cost c₀ ν (L⁻¹, H) else 0) =
        chargeClusterTerm c₀ ν ((L, W), x) T := by
    intro T
    unfold chargeClusterTerm
    dsimp only
    split_ifs <;> simp only [cluster_contribution_reduced] <;> ring
  refine ⟨hagg.1.congr hterm, ?_⟩
  by_cases ht : ν ∈ mixedTreeChargeSet S c₀
  · rw [base_charge_eq_of_hasSum c₀ ν ht ((L, W), x) hagg.2]
    congr 1
    exact tsum_congr hterm
  · rw [base_charge_eq_of_not_mem c₀ ν ht]
    have hz : ∀ T : OrderedMixedTree S, chargeClusterTerm c₀ ν ((L, W), x) T = 0 := by
      intro T
      have hn : ν ∉ mixedMainCharges T.cost c₀ := fun h => ht ⟨T, h⟩
      simp [chargeClusterTerm, hn]
    simp only [hz, tsum_zero, add_zero]

end Hilbert16.MixedLayers.MixedChargeExpansion
