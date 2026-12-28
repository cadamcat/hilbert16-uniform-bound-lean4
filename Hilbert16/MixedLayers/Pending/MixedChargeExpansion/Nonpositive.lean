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
/-! # Passage bounds below nonpositive charges -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

namespace MixedChargeExpansion

theorem mainCharge_nonneg {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    {ν : ℝ} (hν : ν ∈ mixedMainChargeSet S c₀) : 0 ≤ ν := by
  rcases hν with ⟨T, hT⟩ | rfl | rfl
  · exact mixedMainCharge_nonneg hrates hc₀ T hT
  · exact le_rfl
  · exact hc₀

theorem nonpositive_cutoff {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) (word : List (Fin a))
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) {N ε : ℝ} (hN : N ≤ 0) (hε : 0 < ε) :
    ∃ K₁ : ℝ, ∀ q ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius),
      0 ≤ q.1.1.re →
      ‖mixedComplexJet P C word q -
          ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
            mixedChargeFunction (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν q‖ ≤
        K₁ * Real.exp (-((N - ε) * q.1.1.re)) := by
  have hset : {ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N} = ∅ := by
    ext ν
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hν
    exact not_lt.mpr ((mainCharge_nonneg hc₀ hrates hν).trans' hN)
  obtain ⟨M, hM⟩ := P.exists_jet_bound C word
  refine ⟨max M 0, fun q hq hre => ?_⟩
  rw [hset]
  simp only [finsum_mem_empty, sub_zero]
  have hbox : q.2 ∈ mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude)
      (3 / 2 * (mixedTreeSize G).inputRadius) (3 / 2 * (mixedTreeSize G).parameterRadius) := by
    obtain ⟨h1, h2, h3, h4⟩ := hq.2
    have ha := (mixedTreeSize G).amplitude_positive
    have hi := (mixedTreeSize G).input_positive
    have hp := (mixedTreeSize G).parameter_positive
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hb := hM q.1 hq.1 q (by simp) hbox
  have he : 1 ≤ Real.exp (-((N - ε) * q.1.1.re)) :=
    Real.one_le_exp_iff.mpr (by nlinarith)
  exact hb.trans ((le_max_left M 0).trans
    (le_mul_of_one_le_right (le_max_right M 0) he))

end MixedChargeExpansion

end Hilbert16.MixedLayers
