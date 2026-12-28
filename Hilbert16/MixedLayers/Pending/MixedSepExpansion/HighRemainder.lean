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
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeSum
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.TreeMajorant
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Summing the grouped high-contour remainder -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def lowTreeContour {S : MixedSpec} (T : OrderedMixedTree S) (c₀ N : ℝ) (p : ℂ × ℂ) : ℂ :=
  ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
    mixedClusterContribution T.cost c₀ ν
      (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν,
        ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖)
      (p.1, p.2 - (c₀ : ℂ) * p.1)

def highTreeTerm {S : MixedSpec} (T : OrderedMixedTree S) (c₀ N : ℝ)
    (p : ℂ × ℂ) (x : MixedCoefficientPoint S) : ℂ :=
  T.weight x * (exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1 -
    lowTreeContour T c₀ N p)

theorem highTreeTerm_eq_sub {S : MixedSpec} (T : OrderedMixedTree S) (c₀ N : ℝ)
    (p : ℂ × ℂ) (x : MixedCoefficientPoint S) :
    highTreeTerm T c₀ N p x = T.term p.1 p.2 x - T.weight x * lowTreeContour T c₀ N p := by
  simp only [highTreeTerm, OrderedMixedTree.term, mul_sub]
  rfl

theorem high_remainder_sum_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (c₀ N ε M : ℝ) (hM : 0 ≤ M) (p : ℂ × ℂ) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (hb : ∀ T : OrderedMixedTree S,
      ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1 -
        lowTreeContour T c₀ N p‖ ≤
      M * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re))) :
    Summable (fun T : OrderedMixedTree S => highTreeTerm T c₀ N p x) ∧
      ‖∑' T : OrderedMixedTree S, highTreeTerm T c₀ N p x‖ ≤
        (M * mixedContourBase (mixedRoomData S) *
          ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)) *
            Real.exp (-((N - ε) * p.1.re)) := by
  let Kc := mixedContourBase (mixedRoomData S)
  let E := Real.exp (-((N - ε) * p.1.re))
  let g := fun T : OrderedMixedTree S =>
    (M * Kc) * (G.majorant T / (T.eventCount.factorial : ℝ)) * E
  have hg : Summable g := (G.summable.mul_left (M * Kc)).mul_right E
  have hbound (T : OrderedMixedTree S) : ‖highTreeTerm T c₀ N p x‖ ≤ g T := by
    rw [highTreeTerm, norm_mul]
    calc
      _ ≤ ‖T.weight x‖ * (M * (Kc ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) * E) :=
        mul_le_mul_of_nonneg_left (hb T) (norm_nonneg _)
      _ = M * (‖T.weight x‖ * (Kc ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ))) * E := by ring
      _ ≤ M * (Kc * (G.majorant T / (T.eventCount.factorial : ℝ))) * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (weight_mul_contour_le G T x hx) hM) (Real.exp_pos _).le
      _ = g T := by dsimp [g]; ring
  refine ⟨hg.of_norm_bounded hbound, ?_⟩
  simpa only [g, tsum_mul_right, tsum_mul_left, mul_assoc] using
    tsum_of_norm_bounded hg.hasSum hbound

theorem exists_high_remainder_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (N ε : ℝ) (σ : ℕ) (hε : 0 < ε) :
    ∃ T₀ κ₀ δ₀ L₁ M δ : ℝ, 0 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧ 0 ≤ M ∧ 0 < δ ∧
      ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
        ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius),
        L₁ ≤ p.1.re → ‖p.1‖ ≤ p.1.re ^ σ →
        ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ δ * ‖p.1‖ →
        |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δ * p.1.re →
        Summable (fun T : OrderedMixedTree S => highTreeTerm T c₀ N p x) ∧
        ‖∑' T : OrderedMixedTree S, highTreeTerm T c₀ N p x‖ ≤
          M * Real.exp (-((N - ε) * p.1.re)) := by
  obtain ⟨⟨T₀, κ₀, δ₀, hT₀, hκ₀, hδ₀, _, _, hh⟩, _, _⟩ :=
    mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast
  obtain ⟨L₁, KN, δ, hδ, hb⟩ := hh N ε σ hε
  let M := max KN 0 * mixedContourBase (mixedRoomData S) *
    ∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ)
  have hM : 0 ≤ M := by
    dsimp [M]
    have := one_le_mixedContourBase (mixedRoomData S)
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith))
      (tsum_nonneg (fun T => div_nonneg (G.majorant_nonnegative T) (by positivity)))
  refine ⟨T₀, κ₀, δ₀, L₁, M, δ, hT₀, hκ₀, hδ₀, hM, hδ, ?_⟩
  intro p hp x hx hL hσ hH hHre
  apply high_remainder_sum_bound G c₀ N ε (max KN 0) (le_max_right _ _) p x hx
  intro T
  exact (hb T p hp hL hσ hH hHre).trans (by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have := one_le_mixedContourBase (mixedRoomData S)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Hilbert16.MixedLayers.MixedSepExpansion
