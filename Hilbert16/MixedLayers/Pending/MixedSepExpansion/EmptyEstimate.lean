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
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClockDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.EmptyIdentity
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.FreeTerm
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeSum
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # The uniform separated charge estimate before taking word jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem empty_expansion {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) (N ε : ℝ) (σ : ℕ) (hN : 0 < N) (hε : 0 < ε) :
    ∃ M L₀ δ : ℝ, 0 ≤ M ∧ 0 < δ ∧
      ∀ q ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius),
        L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ →
        ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * ‖q.1.1‖ →
        |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ δ * q.1.1.re →
        q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0 →
        ‖P.output q.1 q.2 -
          ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
            mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q‖ ≤
          M * Real.exp (-((N - ε) * q.1.1.re)) := by
  obtain ⟨T₀, κ₀, δ₀, L₁, M, δh, _, hκ₀, hδ₀, hM, hδh, hhigh⟩ :=
    exists_high_remainder_bound G hc₀ hrates hfast N ε σ hε
  obtain ⟨B, δd, hδd, hdomain⟩ :=
    exists_polynomial_comparable_domain c₀ T₀ κ₀ δ₀ hκ₀ hδ₀ σ
  obtain ⟨A, δl, hδl, hlow⟩ := exists_low_charge_sum_identity G hc₀ hrates hfast N
  let δ := min δh (min δd (min δl ε))
  have hδ : 0 < δ := lt_min hδh (lt_min hδd (lt_min hδl hε))
  have hδhi : δ ≤ δh := min_le_left _ _
  have hδdo : δ ≤ δd := (min_le_right _ _).trans (min_le_left _ _)
  have hδlo : δ ≤ δl := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδε : δ ≤ ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let R := 2 * (mixedTreeSize G).inputRadius + |S.stateCenter|
  have hR : 0 ≤ R := by
    dsimp [R]
    have := (mixedTreeSize G).input_positive
    positivity
  refine ⟨R + M, max 0 (max L₁ (max A B)), δ, add_nonneg hR hM, hδ, ?_⟩
  intro q hq hL hσ hH hHre hne
  have hLpos : 0 ≤ q.1.1.re := (le_max_left _ _).trans hL
  have hLhi : L₁ ≤ q.1.1.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLlo : A ≤ q.1.1.re :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLdo : B ≤ q.1.1.re :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hnorm {d : ℝ} (hd : δ ≤ d) :
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ d * ‖q.1.1‖ :=
    hH.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hreal {d : ℝ} (hd : δ ≤ d) :
      |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ d * q.1.1.re :=
    hHre.trans (mul_le_mul_of_nonneg_right hd hLpos)
  have hp := hdomain q.1 hLdo hσ (hnorm hδdo) (hreal hδdo)
  obtain ⟨hs, hb⟩ := hhigh q.1 hp q.2 hq.2 hLhi hσ (hnorm hδhi) (hreal hδhi)
  have hid := hlow q hq.2 hLlo hne (hnorm hδlo)
  have hid' : (∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
      mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q) =
      (if (if S.damped then c₀ else 0) < N then mixedFreeOutput S q.1.2 q.2 else 0) +
        ∑' T : OrderedMixedTree S, T.weight q.2 * lowTreeContour T c₀ N q.1 := hid
  rw [output_sub_low_eq_high G P N q hq.1 hq.2 hs hid']
  calc
    _ ≤ ‖mixedFreeOutput S q.1.2 q.2 -
          (if (if S.damped then c₀ else 0) < N then mixedFreeOutput S q.1.2 q.2 else 0)‖ +
        ‖∑' T : OrderedMixedTree S, highTreeTerm T c₀ N q.1 q.2‖ := norm_add_le _ _
    _ ≤ R * Real.exp (-((N - ε) * q.1.1.re)) +
        M * Real.exp (-((N - ε) * q.1.1.re)) :=
      add_le_add (omitted_free_bound c₀ N ε δ R hN q.1 q.2 hLpos hδε
        (input_norm_le_of_box hq.2) hHre) hb
    _ = _ := by ring

end Hilbert16.MixedLayers.MixedSepExpansion
