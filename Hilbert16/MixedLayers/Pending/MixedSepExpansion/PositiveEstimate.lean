import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClockBall
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalCauchy
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.GroupedJetBound
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.GroupedRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeCalculus
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RemainderIdentityDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RemainderJetIdentity
import Hilbert16.MixedLayers.Rooms
/-! # The positive-cutoff separated expansion for every word -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem fiveQuarters_box_subset_doubled {S : MixedSpec} (G : MixedTreeCoefficients S) :
    mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
      (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) ⊆
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
  intro x hx
  have hA := (mixedTreeSize G).amplitude_positive
  have hI := (mixedTreeSize G).input_positive
  have hP := (mixedTreeSize G).parameter_positive
  exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩

theorem positive_expansion {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (C : MixedCertificate K S)
    (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) (N ε : ℝ) (σ : ℕ) (hN : 0 < N) (hε : 0 < ε) :
    ∃ M L₀ δ : ℝ, 0 < δ ∧ ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
      q.2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) →
      L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ →
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * ‖q.1.1‖ →
      |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ δ * q.1.1.re →
      q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0 →
      ‖mixedComplexJet P C word q - lowChargeJet C c₀ N word q‖ ≤
        M * Real.exp (-((N - ε) * q.1.1.re)) := by
  obtain ⟨A, δi, _, hδi, hid⟩ := exists_remainder_jet_identity G Q C hc₀ hrates hfast P N (σ + 1) hN
  obtain ⟨Li, δc, hδc, hclock⟩ := exists_clock_ball_domain c₀ A δi hδi σ
  obtain ⟨M, Lb, δb, _, hδb, hb⟩ :=
    exists_grouped_remainder_jet_bound G Q C word hc₀ hrates hfast N ε σ hN hε
  let δ := min δc δb
  refine ⟨M, max Li Lb, δ, lt_min hδc hδb, ?_⟩
  intro q hq hL hσ hH hHre hne
  have hnorm (d : ℝ) (hd : δ ≤ d) :
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ d * ‖q.1.1‖ :=
    hH.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hrealpos : 0 ≤ q.1.1.re := by
    have hδ : 0 < δ := lt_min hδc hδb
    nlinarith [abs_nonneg (q.1.2 - (c₀ : ℂ) * q.1.1).re]
  have hreal (d : ℝ) (hd : δ ≤ d) :
      |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ d * q.1.1.re :=
    hHre.trans (mul_le_mul_of_nonneg_right hd hrealpos)
  have hc := hclock q.1 ((le_max_left _ _).trans hL) hσ
    (hnorm δc (min_le_left _ _)) (hreal δc (min_le_left _ _)) (Metric.mem_ball_self one_pos)
  have hdomain : q ∈ remainderIdentityDomain G c₀ A δi (σ + 1) :=
    ⟨⟨hc, fiveQuarters_box_subset_doubled G hq⟩, hne⟩
  have heq := hid word hdomain
  dsimp only at heq
  rw [heq]
  exact hb q hq ((le_max_right _ _).trans hL) hσ
    (hnorm δb (min_le_right _ _)) (hreal δb (min_le_right _ _))

end Hilbert16.MixedLayers.MixedSepExpansion
