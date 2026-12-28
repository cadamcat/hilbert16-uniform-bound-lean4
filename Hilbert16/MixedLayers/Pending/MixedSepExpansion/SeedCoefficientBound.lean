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
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Support
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.TreeMajorant
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Uniform coefficient bounds and support for the separated seed -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_separated_sum_coefficient_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ (B : ℚ) (l : ℕ) (e : ℤ),
      ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius),
        ‖mixedTreeSeparatedSum c₀ ν B l e x‖ ≤ M / ρ ^ e.toNat := by
  classical
  obtain ⟨ρ, K₁, hρ, hK₁, hcoeff⟩ :=
    (mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).2.2 ν hν
  let u : OrderedMixedTree S → ℝ := fun T =>
    K₁ * (mixedContourBase (mixedRoomData S) * (G.majorant T / (T.eventCount.factorial : ℝ)))
  have hu : Summable u := (G.summable.mul_left _).mul_left K₁
  have hup : ∀ T, 0 ≤ u T := by
    intro T
    have hK := one_le_mixedContourBase (mixedRoomData S)
    dsimp [u]
    exact mul_nonneg hK₁ (mul_nonneg (by linarith)
      (div_nonneg (G.majorant_nonnegative T) (by positivity)))
  refine ⟨ρ, ∑' T, u T, hρ, tsum_nonneg hup, ?_⟩
  intro B l e x hx
  have hb : ∀ T : OrderedMixedTree S,
      ‖if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0‖ ≤ u T / ρ ^ e.toNat := by
    intro T
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · rw [if_pos hT, norm_mul]
      calc
        _ ≤ ‖T.weight x‖ * (K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ)) / ρ ^ e.toNat) :=
          mul_le_mul_of_nonneg_left (hcoeff T hT B l e) (norm_nonneg _)
        _ = K₁ * (‖T.weight x‖ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ))) / ρ ^ e.toNat := by ring
        _ ≤ u T / ρ ^ e.toNat := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (weight_mul_contour_le G T x hx) hK₁) (by positivity)
    · rw [if_neg hT, norm_zero]
      exact div_nonneg (hup T) (by positivity)
  simpa only [mixedTreeSeparatedSum, tsum_div_const] using
    tsum_of_norm_bounded (hu.div_const (ρ ^ e.toNat)).hasSum hb

theorem separated_sum_uniform_support {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) :
    ∃ Bs : Finset ℚ, ∃ c : ℕ, ∀ (B : ℚ) (l : ℕ) (e : ℤ),
      (B ∉ Bs ∨ c ≤ l ∨ e < -(c : ℤ)) →
      ∀ x : MixedCoefficientPoint S, mixedTreeSeparatedSum c₀ ν B l e x = 0 := by
  classical
  obtain ⟨Bs, hs⟩ := coefficient_uniform_support hc₀ hrates hfast ν
  let c := ⌊2 * ν / S.fastLower⌋₊ + 1
  refine ⟨Bs, c, ?_⟩
  intro B l e hout x
  unfold mixedTreeSeparatedSum
  trans ∑' _T : OrderedMixedTree S, (0 : ℂ)
  · apply tsum_congr
    intro T
    have hz : mixedSeparatedCoefficient T.cost c₀ ν B l e = 0 := by
      by_contra hn
      obtain ⟨hB, hl, he⟩ := hs T B l e hn
      rcases hout with h | h | h
      · exact h hB
      · exact not_lt_of_ge h hl
      · dsimp [c] at h
        omega
    simp only [hz, mul_zero, ite_self]
  · exact tsum_zero

end Hilbert16.MixedLayers.MixedSepExpansion
