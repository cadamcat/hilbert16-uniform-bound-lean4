import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LaurentMajorant
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Support
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.TreeMajorant
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Absolute convergence of the joint tree and Laurent sums -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_normal_laurent_radius {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (B : ℚ) (l : ℕ) (x : MixedCoefficientPoint S),
      x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
        Summable (fun p : OrderedMixedTree S × ℤ =>
          ‖if ν ∈ mixedMainCharges p.1.cost c₀ then
            p.1.weight x * mixedSeparatedCoefficient p.1.cost c₀ ν B l p.2 * z ^ p.2 else 0‖) := by
  classical
  obtain ⟨ρ, K₁, hρ, hK₁, hcoeff⟩ :=
    (mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν
  obtain ⟨Bs, hsupp⟩ := coefficient_uniform_support hc₀ hrates hfast ν
  refine ⟨ρ, hρ, ?_⟩
  intro B l x hx z hz hzρ
  let c : ℕ := ⌊2 * ν / S.fastLower⌋₊ + 1
  let u : OrderedMixedTree S → ℝ := fun T =>
    K₁ * (mixedContourBase (mixedRoomData S) * (G.majorant T / (T.eventCount.factorial : ℝ)))
  let v : ℤ → ℝ := laurentMajorant c ρ ‖z‖
  have hKpos : 0 < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le zero_lt_one (one_le_mixedContourBase _)
  have hu : Summable u := (G.summable.mul_left _).mul_left K₁
  have hv : Summable v := laurentMajorant_summable c hρ (norm_pos_iff.mpr hz) hzρ
  have hu0 : ∀ T, 0 ≤ u T := by intro T; dsimp [u]; have := G.majorant_nonnegative T; positivity
  have hv0 : ∀ e, 0 ≤ v e := laurentMajorant_nonneg c hρ.le (norm_nonneg z)
  refine (hu.mul_of_nonneg hv hu0 hv0).of_nonneg_of_le (fun p => norm_nonneg _) ?_
  rintro ⟨T, e⟩
  dsimp only
  by_cases hT : ν ∈ mixedMainCharges T.cost c₀
  · rw [if_pos hT]
    by_cases hce : mixedSeparatedCoefficient T.cost c₀ ν B l e = 0
    · simp only [hce, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (hu0 T) (hv0 e)
    · have he : -(c : ℤ) ≤ e := by
        have := (hsupp T B l e hce).2.2
        dsimp [c]
        omega
      have hv' : v e = ‖z‖ ^ e / ρ ^ e.toNat := if_pos he
      have hbound := hcoeff T hT B l e
      rw [norm_mul, norm_mul, norm_zpow, hv']
      calc ‖T.weight x‖ * ‖mixedSeparatedCoefficient T.cost c₀ ν B l e‖ * ‖z‖ ^ e
          ≤ ‖T.weight x‖ *
              (K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
                (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) * ‖z‖ ^ e := by
            gcongr
        _ = K₁ * (‖T.weight x‖ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ))) * (‖z‖ ^ e / ρ ^ e.toNat) := by ring
        _ ≤ u T * (‖z‖ ^ e / ρ ^ e.toNat) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (weight_mul_contour_le G T x hx) hK₁
  · rw [if_neg hT, norm_zero]
    exact mul_nonneg (hu0 T) (hv0 e)

theorem regroup_tree_laurent {S : MixedSpec} (c₀ ν : ℝ) (B : ℚ) (l : ℕ)
    (x : MixedCoefficientPoint S) (z : ℂ)
    (hs : Summable (fun p : OrderedMixedTree S × ℤ =>
      ‖if ν ∈ mixedMainCharges p.1.cost c₀ then
        p.1.weight x * mixedSeparatedCoefficient p.1.cost c₀ ν B l p.2 * z ^ p.2 else 0‖)) :
    (∑' e : ℤ, mixedTreeSeparatedSum c₀ ν B l e x * z ^ e) =
      ∑' T : OrderedMixedTree S, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * ∑' e : ℤ, mixedSeparatedCoefficient T.cost c₀ ν B l e * z ^ e else 0 := by
  classical
  let f : OrderedMixedTree S → ℤ → ℂ := fun T e =>
    if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e * z ^ e else 0
  have hs' : Summable (Function.uncurry f) := hs.of_norm
  have hcomm : (∑' e : ℤ, ∑' T : OrderedMixedTree S, f T e) =
      ∑' T : OrderedMixedTree S, ∑' e : ℤ, f T e := hs'.tsum_comm
  calc
    _ = ∑' e : ℤ, ∑' T : OrderedMixedTree S, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e * z ^ e else 0 := by
      apply tsum_congr
      intro e
      unfold mixedTreeSeparatedSum
      rw [← tsum_mul_right]
      apply tsum_congr
      intro T
      by_cases hT : ν ∈ mixedMainCharges T.cost c₀
      · simp only [if_pos hT]
      · simp only [if_neg hT, zero_mul]
    _ = ∑' T : OrderedMixedTree S, ∑' e : ℤ, if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e * z ^ e else 0 := hcomm
    _ = _ := by
      apply tsum_congr
      intro T
      by_cases hT : ν ∈ mixedMainCharges T.cost c₀
      · simp only [if_pos hT, mul_assoc, tsum_mul_left]
      · simp only [if_neg hT, tsum_zero]

end Hilbert16.MixedLayers.MixedSepExpansion
