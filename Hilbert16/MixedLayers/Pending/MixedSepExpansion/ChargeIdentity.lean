import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterSum
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ContourExpansion
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.IndexSums
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeConvergence
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedEstimate
/-! # Charge functions equal the grouped analytic contour sums -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_charge_contour_identity {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
      q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) →
      L₀ ≤ q.1.1.re → q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0 →
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * ‖q.1.1‖ →
      mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q =
        (if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S q.1.2 q.2 else 0) +
          ∑' T : OrderedMixedTree S, weightedClusterTerm T c₀ ν q.2 q.1.1
            (q.1.2 - (c₀ : ℂ) * q.1.1) ∧
      Summable (fun T : OrderedMixedTree S => weightedClusterTerm T c₀ ν q.2 q.1.1
        (q.1.2 - (c₀ : ℂ) * q.1.1)) := by
  classical
  obtain ⟨L₀, δ₀, hδ₀, hcluster⟩ := exists_cluster_sum_identity G hc₀ hrates hfast ν hν
  obtain ⟨ρ, hρ, hnorm⟩ := exists_residue_index_radius G hc₀ hrates hfast ν hν
  refine ⟨max L₀ 1, min δ₀ (ρ / 2), lt_min hδ₀ (by positivity), ?_⟩
  intro q hx hL hH hsmall
  have hL1 : 1 ≤ q.1.1.re := (le_max_right _ _).trans hL
  have hLne : q.1.1 ≠ 0 := by intro h; rw [h, Complex.zero_re] at hL1; linarith
  have hz : (q.1.2 - (c₀ : ℂ) * q.1.1) / q.1.1 ≠ 0 := div_ne_zero hH hLne
  have hratio : ‖(q.1.2 - (c₀ : ℂ) * q.1.1) / q.1.1‖ < ρ := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hLne)]
    have hle := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    nlinarith [mul_pos hρ (norm_pos_iff.mpr hLne)]
  have hcl := hcluster q.2 hx q.1.1 (q.1.2 - (c₀ : ℂ) * q.1.1)
    ((le_max_left _ _).trans hL) hH
    (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
  refine ⟨?_, hcl.2⟩
  by_cases htree : ν ∈ mixedTreeChargeSet S c₀
  · let v : mixedTreeChargeSet S c₀ := ⟨ν, htree⟩
    have hs := hnorm q.2 hx q.1.1 (q.1.2 - (c₀ : ℂ) * q.1.1) hz hratio
    have heq := chargeFunction_eq_residue_sum c₀ v q hLne hH hs
    change mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q = _ at heq
    rw [heq, hcl.1]
  · have hzero (T : OrderedMixedTree S) : weightedClusterTerm T c₀ ν q.2 q.1.1
        (q.1.2 - (c₀ : ℂ) * q.1.1) = 0 := by
      unfold weightedClusterTerm
      rw [if_neg (fun h => htree ⟨T, h⟩)]
    rw [chargeFunction_of_not_tree c₀ ν q hLne hH htree]
    simp only [hzero, tsum_zero, add_zero]

theorem exists_low_charge_contour_identity {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ ν ∈ mixedMainChargeSet S c₀, ν < N →
      ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
        q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) →
        L₀ ≤ q.1.1.re → q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0 →
        ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * ‖q.1.1‖ →
        mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q =
          (if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S q.1.2 q.2 else 0) +
            ∑' T : OrderedMixedTree S, weightedClusterTerm T c₀ ν q.2 q.1.1
              (q.1.2 - (c₀ : ℂ) * q.1.1) ∧
        Summable (fun T : OrderedMixedTree S => weightedClusterTerm T c₀ ν q.2 q.1.1
          (q.1.2 - (c₀ : ℂ) * q.1.1)) := by
  classical
  let s := {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N}
  have hs : s.Finite := low_main_charges_finite hc₀ hrates N
  letI := hs.fintype
  choose Lν δν hδν hid using
    (fun ν : s => exists_charge_contour_identity G hc₀ hrates hfast ν
      (mainCharge_nonneg hc₀.le hrates ν.property.1))
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finite (Set.finite_range δν)
    (by rintro _ ⟨ν, rfl⟩; exact hδν ν)
  refine ⟨∑ ν : s, |Lν ν|, δ, hδ, ?_⟩
  intro ν hν hνN q hx hL hH hsmall
  let v : s := ⟨ν, hν, hνN⟩
  have hLν : Lν v ≤ ∑ ν : s, |Lν ν| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun ν : s => |Lν ν|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ v))
  exact hid v q hx (hLν.trans hL) hH
    (hsmall.trans (mul_le_mul_of_nonneg_right (hδle _ ⟨v, rfl⟩) (norm_nonneg _)))

end Hilbert16.MixedLayers.MixedSepExpansion
