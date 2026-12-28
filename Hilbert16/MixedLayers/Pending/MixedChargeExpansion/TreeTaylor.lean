import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterSeries
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.WeightBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
/-! # Reordering the weighted tree and Taylor series -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- One term of the double series at a fixed charge and cluster size. -/
def treeTaylorTerm {S : MixedSpec} (c₀ ν : ℝ) (a : ℕ)
    (x : MixedCoefficientPoint S) (H s : ℂ) (T : OrderedMixedTree S) (q : ℕ) : ℂ := by
  classical
  exact if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
    T.weight x * mixedClusterCoefficient T.cost c₀ ν q H * s ^ q else 0

/-- The double series is dominated by the product of the tree majorant and a geometric series. -/
theorem treeTaylorTerm_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    (c₀ ν : ℝ) (a : ℕ) (H s : ℂ) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hcoeff : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
        M * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) / ρ ^ q)
    (T : OrderedMixedTree S) (q : ℕ) :
    ‖treeTaylorTerm c₀ ν a x H s T q‖ ≤
      (M * (2 * mixedContourBase (mixedRoomData S))) *
        ((G.majorant T / (T.eventCount.factorial : ℝ)) * (‖s‖ / ρ) ^ q) := by
  classical
  have hK : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  unfold treeTaylorTerm
  split_ifs with hc
  · have hb := weight_coefficient_bound G T x hx
      (R := 2 * mixedContourBase (mixedRoomData S)) (by positivity) (by linarith)
      hM hρ q _ (hcoeff T hc.1 q)
    rw [norm_mul, norm_pow]
    calc ‖T.weight x * mixedClusterCoefficient T.cost c₀ ν q H‖ * ‖s‖ ^ q ≤
        ((M * (2 * mixedContourBase (mixedRoomData S)) / ρ ^ q) *
          (G.majorant T / (T.eventCount.factorial : ℝ))) * ‖s‖ ^ q :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by rw [div_pow]; ring
  · rw [norm_zero]
    have hm := G.majorant_nonnegative T
    positivity

/-- Absolute summability justifies exchanging the tree and inverse-clock sums. -/
theorem treeTaylorTerm_summable_norm {S : MixedSpec} (G : MixedTreeCoefficients S)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    (c₀ ν : ℝ) (a : ℕ) (H s : ℂ) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hs : ‖s‖ < ρ)
    (hcoeff : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
        M * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) / ρ ^ q) :
    Summable (fun tq : OrderedMixedTree S × ℕ => ‖treeTaylorTerm c₀ ν a x H s tq.1 tq.2‖) := by
  have hg : Summable (fun q : ℕ => (‖s‖ / ρ) ^ q) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ).mpr hs)
  have hu := (G.summable.mul_of_nonneg hg
    (fun T => div_nonneg (G.majorant_nonnegative T) (by positivity))
    (fun q => pow_nonneg (by positivity) q)).mul_left (M * (2 * mixedContourBase (mixedRoomData S)))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun tq => treeTaylorTerm_bound G x hx c₀ ν a H s hM hρ hcoeff tq.1 tq.2) hu

/-- Summing the Taylor coefficients of a fixed cluster size recovers its tree sum. -/
theorem tree_cluster_hasSum {S : MixedSpec} (G : MixedTreeCoefficients S)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    (c₀ ν : ℝ) (a : ℕ) (H s : ℂ) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hs : ‖s‖ < ρ)
    (hcoeff : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
        M * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) / ρ ^ q)
    (hseries : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      HasSum (fun q => mixedClusterCoefficient T.cost c₀ ν q H * s ^ q)
        (mixedReducedCluster T.cost c₀ ν (s, H))) :
    HasSum (fun q => mixedTreeClusterSum c₀ ν a q x H * s ^ q)
      (∑' T : OrderedMixedTree S,
        if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight x * mixedReducedCluster T.cost c₀ ν (s, H) else 0) := by
  classical
  have hn := treeTaylorTerm_summable_norm G x hx c₀ ν a H s hM hρ hs hcoeff
  have ht : Summable (Function.uncurry (treeTaylorTerm c₀ ν a x H s)) := hn.of_norm
  have heqQ : ∀ q, mixedTreeClusterSum c₀ ν a q x H * s ^ q =
      ∑' T : OrderedMixedTree S, treeTaylorTerm c₀ ν a x H s T q := by
    intro q
    rw [mixedTreeClusterSum, ← tsum_mul_right]
    apply tsum_congr
    intro T
    simp only [treeTaylorTerm]
    split_ifs <;> simp
  have heqT : ∀ T : OrderedMixedTree S, (∑' q, treeTaylorTerm c₀ ν a x H s T q) =
      if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
        T.weight x * mixedReducedCluster T.cost c₀ ν (s, H) else 0 := by
    intro T
    by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
    · simp only [treeTaylorTerm, if_pos hc]
      simpa only [mul_assoc] using ((hseries T hc.1).mul_left (T.weight x)).tsum_eq
    · simp [treeTaylorTerm, hc]
  have houter : Summable (fun q => mixedTreeClusterSum c₀ ν a q x H * s ^ q) :=
    (ht.prod_symm.prod).congr (fun q => (heqQ q).symm)
  have he : (∑' q, mixedTreeClusterSum c₀ ν a q x H * s ^ q) =
      (∑' T : OrderedMixedTree S,
        if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight x * mixedReducedCluster T.cost c₀ ν (s, H) else 0) := by
    calc (∑' q, mixedTreeClusterSum c₀ ν a q x H * s ^ q) =
        ∑' q, ∑' T : OrderedMixedTree S, treeTaylorTerm c₀ ν a x H s T q := by simp_rw [heqQ]
      _ = ∑' T : OrderedMixedTree S, ∑' q, treeTaylorTerm c₀ ν a x H s T q := ht.tsum_comm
      _ = _ := by simp_rw [heqT]
  rw [← he]
  exact houter.hasSum

end Hilbert16.MixedLayers.MixedChargeExpansion
