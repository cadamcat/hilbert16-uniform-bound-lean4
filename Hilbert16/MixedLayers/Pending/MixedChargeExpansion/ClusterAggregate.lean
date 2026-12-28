import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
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
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.TreeTaylor
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # Summing the finitely many cluster sizes at one charge -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem cluster_card_bound {S : MixedSpec} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (T : OrderedMixedTree S) (ν : ℝ) :
    (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / S.fastLower⌋₊ + 1 :=
  mixedCollisionCluster_card_le S.fastLower_positive T
    (mixedMainCost_pair_lower hrates hfast hc₀ T)

theorem cluster_sum_eq_zero {S : MixedSpec} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (a q : ℕ) (ha : ⌊2 * ν / S.fastLower⌋₊ < a)
    (x : MixedCoefficientPoint S) (H : ℂ) :
    mixedTreeClusterSum c₀ ν a q x H = 0 := by
  classical
  unfold mixedTreeClusterSum
  refine (tsum_congr fun T => ?_).trans tsum_zero
  split_ifs with h
  · have hb := cluster_card_bound hc₀ hrates hfast T ν
    have he := h.2
    omega
  · rfl

/-- A finite outer support permits summation of the full product index. -/
theorem summable_prod_finite_fst {ι : Type*} (f : ℕ × ι → ℂ) (d : ℕ)
    (hf : ∀ a, Summable (fun i => f (a, i)))
    (hz : ∀ a, d < a → ∀ i, f (a, i) = 0) : Summable f := by
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun a => (hf a).norm, ?_⟩
  apply summable_of_ne_finset_zero (s := Finset.range (d + 1))
  intro a ha
  have hd : d < a := by simp only [Finset.mem_range] at ha; omega
  simp only [hz a hd, norm_zero, tsum_zero]

/-- The tree sum of a fixed cluster size is itself absolutely convergent. -/
theorem tree_cluster_summable {S : MixedSpec} (G : MixedTreeCoefficients S)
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
    Summable (fun T : OrderedMixedTree S =>
      if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
        T.weight x * mixedReducedCluster T.cost c₀ ν (s, H) else 0) := by
  classical
  have ht := (treeTaylorTerm_summable_norm G x hx c₀ ν a H s hM hρ hs hcoeff).of_norm
  apply ht.prod.congr
  intro T
  by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
  · simp only [treeTaylorTerm, if_pos hc]
    simpa only [mul_assoc] using ((hseries T hc.1).mul_left (T.weight x)).tsum_eq
  · simp [treeTaylorTerm, hc]

/-- A cluster integral at its defining radius is the reduced cluster with its clock factors. -/
theorem cluster_contribution_reduced {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (L H : ℂ) :
    mixedClusterContribution cost c₀ ν
      (1 + ∑ j ∈ mixedCollisionCluster cost c₀ ν, ‖((cost j).2 : ℂ)‖ * ‖H‖) (L, H) =
      Complex.exp (-(ν : ℂ) * L) * L ^ ((mixedCollisionCluster cost c₀ ν).card - 1) *
        mixedReducedCluster cost c₀ ν (L⁻¹, H) := by
  rfl

set_option maxHeartbeats 400000 in
/-- At one charge, the power series summed over all cluster sizes equals the cluster tree sum. -/
theorem cluster_aggregate {S : MixedSpec} (G : MixedTreeCoefficients S)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (H L : ℂ) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hs : ‖L⁻¹‖ < ρ)
    (hcoeff : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
      ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
        M * ((2 * mixedContourBase (mixedRoomData S)) ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) / ρ ^ q)
    (hseries : ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ →
      HasSum (fun q => mixedClusterCoefficient T.cost c₀ ν q H * (L⁻¹) ^ q)
        (mixedReducedCluster T.cost c₀ ν (L⁻¹, H))) :
    Summable (fun T : OrderedMixedTree S => if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * Complex.exp (-(ν : ℂ) * L) *
        L ^ ((mixedCollisionCluster T.cost c₀ ν).card - 1) *
          mixedReducedCluster T.cost c₀ ν (L⁻¹, H) else 0) ∧
    HasSum (fun aq : ℕ × ℕ => mixedTreeClusterSum c₀ ν aq.1 aq.2 x H *
      Complex.exp (-(ν : ℂ) * L) * L ^ aq.1 * (L⁻¹) ^ aq.2)
      (∑' T : OrderedMixedTree S, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * Complex.exp (-(ν : ℂ) * L) *
          L ^ ((mixedCollisionCluster T.cost c₀ ν).card - 1) *
            mixedReducedCluster T.cost c₀ ν (L⁻¹, H) else 0) := by
  classical
  let d : ℕ := ⌊2 * ν / S.fastLower⌋₊
  let f : ℕ × ℕ → ℂ := fun aq => mixedTreeClusterSum c₀ ν aq.1 aq.2 x H *
    Complex.exp (-(ν : ℂ) * L) * L ^ aq.1 * (L⁻¹) ^ aq.2
  let g : ℕ × OrderedMixedTree S → ℂ := fun aT =>
    if ν ∈ mixedMainCharges aT.2.cost c₀ ∧ (mixedCollisionCluster aT.2.cost c₀ ν).card = aT.1 + 1 then
      aT.2.weight x * Complex.exp (-(ν : ℂ) * L) * L ^ aT.1 *
        mixedReducedCluster aT.2.cost c₀ ν (L⁻¹, H) else 0
  have hsum : ∀ a, HasSum (fun q => f (a, q)) (∑' T, g (a, T)) := by
    intro a
    have ht := (tree_cluster_hasSum G x hx c₀ ν a H L⁻¹ hM hρ hs hcoeff hseries).mul_left
      (Complex.exp (-(ν : ℂ) * L) * L ^ a)
    convert ht using 1
    · ext q; dsimp [f]; ring
    · rw [← tsum_mul_left]
      apply tsum_congr
      intro T
      dsimp [g]
      split_ifs <;> ring
  have hf : Summable f := summable_prod_finite_fst f d
    (fun a => (hsum a).summable) (by
      intro a ha q
      dsimp [f]
      rw [cluster_sum_eq_zero hc₀ hrates hfast ν a q ha x H]
      ring)
  have hg : Summable g := summable_prod_finite_fst g d (by
      intro a
      have ht := (tree_cluster_summable G x hx c₀ ν a H L⁻¹ hM hρ hs hcoeff hseries).mul_left
        (Complex.exp (-(ν : ℂ) * L) * L ^ a)
      apply ht.congr
      intro T
      dsimp [g]
      split_ifs <;> ring) (by
      intro a ha T
      dsimp [g]
      split_ifs with h
      · have hb := cluster_card_bound hc₀ hrates hfast T ν
        have he := h.2
        omega
      · rfl)
  have heq : ∀ T : OrderedMixedTree S, (∑' a, g (a, T)) =
      if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * Complex.exp (-(ν : ℂ) * L) *
          L ^ ((mixedCollisionCluster T.cost c₀ ν).card - 1) *
            mixedReducedCluster T.cost c₀ ν (L⁻¹, H) else 0 := by
    intro T
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · have hpos : 0 < (mixedCollisionCluster T.cost c₀ ν).card := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hT
        apply Finset.card_pos.mpr
        exact ⟨j, by simp [mixedCollisionCluster, hj]⟩
      rw [if_pos hT]
      rw [tsum_eq_single ((mixedCollisionCluster T.cost c₀ ν).card - 1)]
      · simp [g, hT, Nat.sub_add_cancel hpos]
      · intro a ha
        have hn : (mixedCollisionCluster T.cost c₀ ν).card ≠ a + 1 := by omega
        simp [g, hn]
    · simp [g, hT]
  have hprod : (∑' aq, f aq) = ∑' a, ∑' q, f (a, q) := hf.tsum_prod
  have hmiddle : (∑' a, ∑' q, f (a, q)) = ∑' a, ∑' T, g (a, T) :=
    tsum_congr (fun a => (hsum a).tsum_eq)
  have hcomm : (∑' a, ∑' T, g (a, T)) = ∑' T, ∑' a, g (a, T) :=
    (Summable.tsum_comm (f := fun a T => g (a, T)) hg).symm
  have he : (∑' aq, f aq) =
      ∑' T : OrderedMixedTree S, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * Complex.exp (-(ν : ℂ) * L) *
          L ^ ((mixedCollisionCluster T.cost c₀ ν).card - 1) *
            mixedReducedCluster T.cost c₀ ν (L⁻¹, H) else 0 := calc
    (∑' aq, f aq) = ∑' a, ∑' q, f (a, q) := hprod
    _ = ∑' a, ∑' T, g (a, T) := hmiddle
    _ = ∑' T, ∑' a, g (a, T) := hcomm
    _ = _ := tsum_congr heq
  refine ⟨(hg.prod_symm.prod).congr heq, ?_⟩
  rw [← he]
  exact hf.hasSum

end Hilbert16.MixedLayers.MixedChargeExpansion
