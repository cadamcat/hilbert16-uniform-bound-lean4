import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.FreeTerm
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalSum
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
/-! # The analytic grouped remainder and its uniform exponential bound -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def groupedRemainder (S : MixedSpec) (c₀ N : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  (mixedFreeOutput S q.1.2 q.2 -
    if (if S.damped then c₀ else 0) < N then mixedFreeOutput S q.1.2 q.2 else 0) +
      ∑' T : OrderedMixedTree S, highTreeTerm T c₀ N q.1 q.2

theorem freeOutput_analytic (S : MixedSpec) :
    AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => mixedFreeOutput S q.1.2 q.2)
      univ := by
  let πW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πz : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) _).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S))))
  unfold mixedFreeOutput
  by_cases hd : S.damped = true
  · simp only [hd, ↓reduceIte]
    exact ((πW.analyticOnNhd univ).neg.cexp).mul (πz.analyticOnNhd univ)
  · simp only [hd, ↓reduceIte]
    exact πz.analyticOnNhd univ

theorem highNormalClockDomain_mono {c₀ A δ δ' : ℝ} {σ : ℕ}
    (hA : 1 ≤ A) (hδ : δ ≤ δ') :
    highNormalClockDomain c₀ A δ σ ⊆ highNormalClockDomain c₀ A δ' σ := by
  intro p hp
  refine ⟨hp.1, hp.2.1, ?_, ?_⟩
  · exact hp.2.2.1.trans_le (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  · exact hp.2.2.2.trans_le (mul_le_mul_of_nonneg_right hδ (by linarith [hp.1]))

theorem exists_grouped_remainder_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (N ε : ℝ) (σ : ℕ) (hN : 0 < N) (hε : 0 < ε) :
    ∃ A δ M : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 ≤ M ∧
      AnalyticOnNhd ℂ (groupedRemainder S c₀ N)
        (highNormalClockDomain c₀ A δ σ ×ˢ
          mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
            (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) ∧
      ∀ q ∈ highNormalClockDomain c₀ A δ σ ×ˢ
          mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
            (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius),
        Summable (fun T : OrderedMixedTree S => highTreeTerm T c₀ N q.1 q.2) ∧
        ‖groupedRemainder S c₀ N q‖ ≤ M * Real.exp (-((N - ε) * q.1.1.re)) := by
  obtain ⟨A, δ₀, M₀, hA, hδ₀, hM₀, hana, hb⟩ :=
    exists_high_normal_data G Q hc₀ hrates hfast N ε σ hε
  let δ := min δ₀ ε
  let U := highNormalClockDomain c₀ A δ σ ×ˢ
    mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)
  let u : OrderedMixedTree S → ℝ := fun T =>
    (M₀ * mixedContourBase (mixedRoomData S)) * (G.majorant T / (T.eventCount.factorial : ℝ))
  have hu : Summable u := G.summable.mul_left _
  have hupos : ∀ T, 0 ≤ u T := by
    intro T
    have := one_le_mixedContourBase (mixedRoomData S)
    dsimp [u]
    exact mul_nonneg (mul_nonneg hM₀ (by linarith))
      (div_nonneg (G.majorant_nonnegative T) (by positivity))
  have hbound : ∀ (T : OrderedMixedTree S) q, q ∈ U →
      ‖highTreeTerm T c₀ N q.1 q.2‖ ≤ u T * Real.exp (-((N - ε) * q.1.1.re)) := by
    intro T q hq
    exact hb T q.1 (highNormalClockDomain_mono hA (min_le_left _ _) hq.1) q.2 hq.2
  have hsum : AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
      ∑' T : OrderedMixedTree S, highTreeTerm T c₀ N q.1 q.2) U := by
    apply analytic_tsum_of_continuous_majorant
      ((highNormalClockDomain_isOpen c₀ A δ σ).prod (coefficientBox_isOpen _ _ _ _))
      (fun T => (hana T).mono ?_) hu hupos (by fun_prop) hbound
    exact fun q hq => ⟨highNormalClockDomain_mono hA (min_le_left _ _) hq.1, hq.2⟩
  have hfree := (freeOutput_analytic S).mono (subset_univ U)
  have hfree' : AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
      mixedFreeOutput S q.1.2 q.2 -
        if (if S.damped then c₀ else 0) < N then mixedFreeOutput S q.1.2 q.2 else 0) U := by
    by_cases hcut : (if S.damped then c₀ else 0) < N
    · simp only [if_pos hcut]
      exact hfree.sub hfree
    · simp only [if_neg hcut]
      exact hfree.sub analyticOnNhd_const
  let R := 2 * (mixedTreeSize G).inputRadius + |S.stateCenter|
  have hR : 0 ≤ R := by
    dsimp [R]
    have := (mixedTreeSize G).input_positive
    positivity
  refine ⟨A, δ, R + ∑' T, u T, hA, lt_min hδ₀ hε,
    add_nonneg hR (tsum_nonneg hupos), hfree'.add hsum, ?_⟩
  intro q hq
  have hs := (hu.mul_right (Real.exp (-((N - ε) * q.1.1.re)))).of_norm_bounded
    (fun T => hbound T q hq)
  refine ⟨hs, ?_⟩
  have hh : ‖∑' T : OrderedMixedTree S, highTreeTerm T c₀ N q.1 q.2‖ ≤
      (∑' T, u T) * Real.exp (-((N - ε) * q.1.1.re)) := by
    simpa only [tsum_mul_right] using
      tsum_of_norm_bounded (hu.mul_right (Real.exp (-((N - ε) * q.1.1.re)))).hasSum
        (fun T => hbound T q hq)
  have hf := omitted_free_bound c₀ N ε δ R hN q.1 q.2
    (by linarith [hq.1.1]) (min_le_right _ _) (input_norm_le_of_box hq.2) hq.1.2.2.2.le
  exact (norm_add_le _ _).trans ((add_le_add hf hh).trans_eq (by ring))

end Hilbert16.MixedLayers.MixedSepExpansion
