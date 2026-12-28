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
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeIdentity
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClusterSum
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ContourExpansion
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # The low-charge truncation as a tree sum of grouped contours -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem sum_weightedClusterTerm {S : MixedSpec} (T : OrderedMixedTree S) (c₀ N : ℝ)
    (Γ : Finset ℝ) (hΓ : ∀ ν, ν ∈ Γ ↔ ν ∈ mixedMainChargeSet S c₀ ∧ ν < N)
    (x : MixedCoefficientPoint S) (L H : ℂ) :
    (∑ ν ∈ Γ, weightedClusterTerm T c₀ ν x L H) =
      T.weight x * ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
        mixedClusterContribution T.cost c₀ ν
          (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (L, H) := by
  classical
  have hsets : Γ.filter (fun ν => ν ∈ mixedMainCharges T.cost c₀) =
      (mixedMainCharges T.cost c₀).filter (· < N) := by
    ext ν
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hν, hT⟩
      exact ⟨hT, ((hΓ ν).mp hν).2⟩
    · rintro ⟨hT, hνN⟩
      exact ⟨(hΓ ν).mpr ⟨Or.inl ⟨T, hT⟩, hνN⟩, hT⟩
  unfold weightedClusterTerm
  rw [← Finset.sum_filter, hsets, Finset.mul_sum]

theorem exists_low_charge_sum_identity {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (N : ℝ) :
    ∃ L₀ δ : ℝ, 0 < δ ∧ ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
      q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) →
      L₀ ≤ q.1.1.re → q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0 →
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * ‖q.1.1‖ →
      (∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
        mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q) =
        (if (if S.damped then c₀ else 0) < N then mixedFreeOutput S q.1.2 q.2 else 0) +
          ∑' T : OrderedMixedTree S, T.weight q.2 *
            ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
              mixedClusterContribution T.cost c₀ ν
                (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν,
                  ‖((T.cost j).2 : ℂ)‖ * ‖q.1.2 - (c₀ : ℂ) * q.1.1‖)
                (q.1.1, q.1.2 - (c₀ : ℂ) * q.1.1) := by
  classical
  obtain ⟨L₀, δ, hδ, hid⟩ := exists_low_charge_contour_identity G hc₀ hrates hfast N
  have hs := low_main_charges_finite hc₀ hrates N
  let Γ := hs.toFinset
  have hΓ (ν : ℝ) : ν ∈ Γ ↔ ν ∈ mixedMainChargeSet S c₀ ∧ ν < N :=
    Set.Finite.mem_toFinset hs
  refine ⟨L₀, δ, hδ, ?_⟩
  intro q hx hL hH hsmall
  let d : ℝ := if S.damped then c₀ else 0
  have hd : d ∈ mixedMainChargeSet S c₀ := by
    cases h : S.damped
    · exact Or.inr (Or.inl (by simp only [d, h, Bool.false_eq_true, if_false]))
    · exact Or.inr (Or.inr (by simp only [d, h, if_true]))
  have hfree : (∑ ν ∈ Γ, if d = ν then mixedFreeOutput S q.1.2 q.2 else 0) =
      if d < N then mixedFreeOutput S q.1.2 q.2 else 0 := by
    calc
      _ = if d ∈ Γ then mixedFreeOutput S q.1.2 q.2 else 0 := by simp
      _ = _ := by simp only [hΓ, hd, true_and]
  have hterms (ν : ℝ) (hν : ν ∈ Γ) :=
    hid ν ((hΓ ν).mp hν).1 ((hΓ ν).mp hν).2 q hx hL hH hsmall
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  change (∑ ν ∈ Γ, _) = _
  calc
    _ = ∑ ν ∈ Γ, ((if d = ν then mixedFreeOutput S q.1.2 q.2 else 0) +
        ∑' T : OrderedMixedTree S, weightedClusterTerm T c₀ ν q.2 q.1.1
          (q.1.2 - (c₀ : ℂ) * q.1.1)) := by
      apply Finset.sum_congr rfl
      intro ν hν
      exact (hterms ν hν).1
    _ = (if d < N then mixedFreeOutput S q.1.2 q.2 else 0) +
        ∑ ν ∈ Γ, ∑' T : OrderedMixedTree S, weightedClusterTerm T c₀ ν q.2 q.1.1
          (q.1.2 - (c₀ : ℂ) * q.1.1) := by rw [Finset.sum_add_distrib, hfree]
    _ = (if d < N then mixedFreeOutput S q.1.2 q.2 else 0) +
        ∑' T : OrderedMixedTree S, ∑ ν ∈ Γ, weightedClusterTerm T c₀ ν q.2 q.1.1
          (q.1.2 - (c₀ : ℂ) * q.1.1) := by
      congr 1
      exact (Summable.tsum_finsetSum (fun ν hν => (hterms ν hν).2)).symm
    _ = _ := by
      congr 1
      apply tsum_congr
      intro T
      exact sum_weightedClusterTerm T c₀ N Γ hΓ q.2 q.1.1 (q.1.2 - (c₀ : ℂ) * q.1.1)

end Hilbert16.MixedLayers.MixedSepExpansion
