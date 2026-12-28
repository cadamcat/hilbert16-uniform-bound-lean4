import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-!
# Nonpositive cutoffs in the separated charge expansion
-/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

theorem mainCharge_nonneg {S : MixedSpec} {c₀ ν : ℝ} (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hν : ν ∈ mixedMainChargeSet S c₀) : 0 ≤ ν := by
  rcases hν with ⟨T, hT⟩ | rfl | rfl
  · exact mixedMainCharge_nonneg hrates hc₀ T hT
  · exact le_refl 0
  · exact hc₀

theorem lowCharges_eq_empty {S : MixedSpec} {c₀ N : ℝ} (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hN : N ≤ 0) : {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ν hν
  exact (not_lt_of_ge ((mainCharge_nonneg hc₀ hrates hν.1).trans' hN)) hν.2

theorem nonpositive_expansion {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) (word : List (Fin a))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) (N ε : ℝ) (hN : N ≤ 0) (hε : 0 < ε) :
    ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ q ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius),
      L₀ ≤ q.1.1.re →
      ‖mixedComplexJet P C word q -
          ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
            mixedSepChargeFunction (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν q‖ ≤
        K₁ * Real.exp (-((N - ε) * q.1.1.re)) := by
  classical
  obtain ⟨M, hM⟩ := P.exists_jet_bound C word
  refine ⟨max M 0, 0, 1, by norm_num, ?_⟩
  intro q hq hL
  have hbox : q.2 ∈ mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude)
      (3 / 2 * (mixedTreeSize G).inputRadius) (3 / 2 * (mixedTreeSize G).parameterRadius) := by
    rcases hq.2 with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [(mixedTreeSize G).amplitude_positive]
    · linarith [(mixedTreeSize G).amplitude_positive]
    · linarith [(mixedTreeSize G).input_positive]
    · linarith [(mixedTreeSize G).parameter_positive]
  have hbound := hM q.1 hq.1 q (by simp) hbox
  have hexp : 1 ≤ Real.exp (-((N - ε) * q.1.1.re)) := by
    apply Real.one_le_exp_iff.mpr
    have : N - ε ≤ 0 := by linarith
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg this hL)
  rw [lowCharges_eq_empty hc₀.le hrates hN]
  simpa using hbound.trans ((le_max_left M 0).trans
    (le_mul_of_one_le_right (le_max_right M 0) hexp))

end Hilbert16.MixedLayers.MixedSepExpansion
