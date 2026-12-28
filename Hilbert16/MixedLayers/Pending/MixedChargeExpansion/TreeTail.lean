import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowCharges
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Reconstruction
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.WeightBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
/-! # Summing weighted contour remainders -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The residual convolution after removing the low cluster integrals. -/
def treeHighTerm {S : MixedSpec} (c₀ N : ℝ)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) (T : OrderedMixedTree S) : ℂ :=
  T.weight x.2 *
    (exponentialConvolution (List.ofFn (mixedExactCosts T.cost x.1.1 x.1.2)) x.1.1 -
      lowClusterValue c₀ N x.1 T)

/-- The room scaling absorbs the contour base before the tree remainders are summed. -/
theorem weighted_remainder_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    (R : OrderedMixedTree S → ℂ) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hR : ∀ T, ‖R T‖ ≤ M *
      (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) * E) :
    Summable (fun T => T.weight x * R T) ∧
      ‖∑' T, T.weight x * R T‖ ≤ M * mixedContourBase (mixedRoomData S) *
        (∑' T, G.majorant T / (T.eventCount.factorial : ℝ)) * E := by
  let K := mixedContourBase (mixedRoomData S)
  have hK : 1 ≤ K := one_le_mixedContourBase _
  have hterm : ∀ T : OrderedMixedTree S, ‖T.weight x * R T‖ ≤
      (M * K * E) * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
    intro T
    rw [norm_mul]
    calc ‖T.weight x‖ * ‖R T‖ ≤ ‖T.weight x‖ *
        (M * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) * E) :=
          mul_le_mul_of_nonneg_left (hR T) (norm_nonneg _)
      _ = (M * E) * (‖T.weight x‖ *
          (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) := by ring
      _ ≤ (M * E) * (K * (G.majorant T / (T.eventCount.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (weight_contour_bound G T x hx (by linarith) (by dsimp [K]; linarith))
          (mul_nonneg hM hE)
      _ = _ := by ring
  have hdom := G.summable.mul_left (M * K * E)
  have hnorm : Summable (fun T : OrderedMixedTree S => ‖T.weight x * R T‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
  refine ⟨hnorm.of_norm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc (∑' T : OrderedMixedTree S, ‖T.weight x * R T‖) ≤
      ∑' T : OrderedMixedTree S, (M * K * E) *
        (G.majorant T / (T.eventCount.factorial : ℝ)) :=
      hnorm.tsum_le_tsum hterm hdom
    _ = _ := by rw [tsum_mul_left]; ring

/-- The exact passage tail is its summed tree remainder and the omitted free solution. -/
theorem passage_tree_remainder {S : MixedSpec} (G : MixedTreeCoefficients S) {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (N : ℝ) (s : Finset ℝ)
    (hs : ∀ ν, ν ∈ s ↔ ν ∈ mixedMainChargeSet S c₀ ∧ ν < N)
    (p : ℂ × ℂ) (hp : p ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (hrec : ∀ ν ∈ s, Summable (chargeClusterTerm c₀ ν (p, x)) ∧
      mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν (p, x) =
        (if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S p.2 x else 0) +
          ∑' T : OrderedMixedTree S, chargeClusterTerm c₀ ν (p, x) T) :
    P.output p x - (∑ ν ∈ s, mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν (p, x)) =
      (if (if S.damped then c₀ else 0) < N then 0 else mixedFreeOutput S p.2 x) +
        ∑' T : OrderedMixedTree S, treeHighTerm c₀ N (p, x) T := by
  classical
  have hlow : Summable (fun T : OrderedMixedTree S => T.weight x * lowClusterValue c₀ N p T) :=
    (summable_sum (fun ν hν => (hrec ν hν).1)).congr
      (lowClusterValue_eq_sum c₀ N s hs (p, x))
  have ht : HasSum (fun T : OrderedMixedTree S => treeHighTerm c₀ N (p, x) T)
      (P.output p x - mixedFreeOutput S p.2 x -
        ∑' T : OrderedMixedTree S, T.weight x * lowClusterValue c₀ N p T) := by
    apply ((P.tree_expansion p hp x hx).sub hlow.hasSum).congr_fun
    intro T
    unfold treeHighTerm
    rw [mul_sub]
    rfl
  rw [low_charge_sum_eq c₀ N s hs (p, x) hrec, ht.tsum_eq]
  split_ifs <;> ring

end Hilbert16.MixedLayers.MixedChargeExpansion
