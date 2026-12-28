import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterSeries
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.WeightBound
/-! # Numerical majorants of the actual cluster coefficient sums -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Absorbing the contour growth before summing controls every cluster size. -/
theorem cluster_coefficient_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (x : MixedCoefficientPoint S) (hx : x ∈ coefficientBox4 G)
    (c₀ ν : ℝ) (a q : ℕ) (H : ℂ) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hb : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
        M * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) / ρ ^ q) :
    ‖mixedTreeClusterSum c₀ ν a q x H‖ ≤
      (M * (2 * mixedContourBase (mixedRoomData S)) *
        (∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ))) / ρ ^ q := by
  classical
  let f : OrderedMixedTree S → ℂ := fun T =>
    if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
      T.weight x * mixedClusterCoefficient T.cost c₀ ν q H else 0
  let b : OrderedMixedTree S → ℝ := fun T =>
    (M * (2 * mixedContourBase (mixedRoomData S)) / ρ ^ q) *
      (G.majorant T / (T.eventCount.factorial : ℝ))
  have hK := one_le_mixedContourBase (mixedRoomData S)
  have hbound : ∀ T, ‖f T‖ ≤ b T := by
    intro T
    dsimp [f, b]
    split_ifs with h
    · exact weight_coefficient_bound G T x hx (by positivity) (by linarith)
        hM hρ q _ (hb T h.1)
    · rw [norm_zero]
      have hm := G.majorant_nonnegative T
      positivity
  have hbs : Summable b := G.summable.mul_left _
  have hfs : Summable (fun T => ‖f T‖) :=
    Summable.of_nonneg_of_le (fun T => norm_nonneg _) hbound hbs
  change ‖∑' T, f T‖ ≤ _
  calc ‖∑' T, f T‖ ≤ ∑' T, ‖f T‖ := norm_tsum_le_tsum_norm hfs
    _ ≤ ∑' T, b T := hfs.tsum_le_tsum hbound hbs
    _ = _ := by rw [tsum_mul_left]; ring

/-- At fixed charge the same inverse geometric radius bounds all cluster sizes,
coefficient points in the four-fraction box, and detunings in a fixed ball. -/
theorem exists_cluster_coefficient_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Hb : ℝ, 1 ≤ Hb → ∃ D : ℝ, 0 ≤ D ∧
      ∀ x ∈ coefficientBox4 G, ∀ H : ℂ, ‖H‖ < Hb → ∀ a q : ℕ,
        ‖mixedTreeClusterSum c₀ ν a q x H‖ ≤ D / (τ / Hb) ^ q := by
  obtain ⟨τ, B, A, hτ, hB, hA, hs⟩ := exists_cluster_series hc₀ hrates hfast ν hν
  refine ⟨τ, hτ, fun Hb hHb => ?_⟩
  let M := B * Hb * Real.exp (B * Hb) * A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M * (2 * mixedContourBase (mixedRoomData S)) *
    (∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)), ?_, ?_⟩
  · have hK := one_le_mixedContourBase (mixedRoomData S)
    have hsum : 0 ≤ ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ) :=
      tsum_nonneg (fun T => div_nonneg (G.majorant_nonnegative T) (by positivity))
    positivity
  · intro x hx H hH a q
    apply cluster_coefficient_bound G x hx c₀ ν a q H hM (div_pos hτ (by linarith))
    intro T hT
    have hb := (hs Hb hHb T hT H hH).2 q
    dsimp [M]
    convert hb using 1 <;> ring

end Hilbert16.MixedLayers.MixedChargeExpansion
