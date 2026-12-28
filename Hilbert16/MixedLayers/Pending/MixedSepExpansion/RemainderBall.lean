import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClockBall
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.CoefficientBall
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.GroupedRemainder
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
import Hilbert16.MixedLayers.Rooms
/-! # Uniform analytic bounds on fixed balls for the grouped remainder -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_grouped_remainder_ball_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (N ε : ℝ) (σ : ℕ) (hN : 0 < N) (hε : 0 < ε) :
    ∃ M L₀ δ r : ℝ, 0 ≤ M ∧ 0 < δ ∧ 0 < r ∧
      ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
        q.2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
          (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) →
        L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ →
        ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * ‖q.1.1‖ →
        |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ δ * q.1.1.re →
        AnalyticOnNhd ℂ (groupedRemainder S c₀ N) (Metric.ball q r) ∧
          ∀ q' ∈ Metric.ball q r,
            ‖groupedRemainder S c₀ N q'‖ ≤ M * Real.exp (-((N - ε) * q.1.1.re)) := by
  obtain ⟨A, δ₀, M₀, _, hδ₀, hM₀, hana, hb⟩ :=
    exists_grouped_remainder_bound G Q hc₀ hrates hfast N ε (σ + 1) hN hε
  obtain ⟨L₀, δ, hδ, hclock⟩ := exists_clock_ball_domain c₀ A δ₀ hδ₀ σ
  obtain ⟨r, hr, hr1, hcoeff⟩ := exists_coefficient_ball_radius G
  refine ⟨M₀ * Real.exp |N - ε|, L₀, δ, r, mul_nonneg hM₀ (Real.exp_pos _).le,
    hδ, hr, ?_⟩
  intro q hq hL hσ hH hHre
  have hsub : Metric.ball q r ⊆ highNormalClockDomain c₀ A δ₀ (σ + 1) ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
    intro q' hq'
    obtain ⟨hc, hx⟩ := hcoeff q hq q' hq'
    exact ⟨hclock q.1 hL hσ hH hHre hc, hx⟩
  refine ⟨hana.mono hsub, ?_⟩
  intro q' hq'
  have hd : ‖q' - q‖ < 1 := by
    have hh : ‖q' - q‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hq'
    exact hh.trans_le hr1
  have hreal : |q'.1.1.re - q.1.1.re| ≤ 1 := by
    have hh := Complex.abs_re_le_norm (q'.1.1 - q.1.1)
    simp only [Complex.sub_re] at hh
    exact hh.trans (((norm_fst_le (q' - q).1).trans (norm_fst_le (q' - q))).trans hd.le)
  have hshift : -(N - ε) * (q'.1.1.re - q.1.1.re) ≤ |N - ε| := by
    calc
      _ ≤ |(N - ε) * (q'.1.1.re - q.1.1.re)| := by simpa only [neg_mul] using neg_le_abs ((N - ε) * _)
      _ = |N - ε| * |q'.1.1.re - q.1.1.re| := abs_mul _ _
      _ ≤ |N - ε| * 1 := mul_le_mul_of_nonneg_left hreal (abs_nonneg _)
      _ = _ := mul_one _
  have hexp : Real.exp (-((N - ε) * q'.1.1.re)) ≤
      Real.exp |N - ε| * Real.exp (-((N - ε) * q.1.1.re)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  exact (hb q' (hsub hq')).2.trans ((mul_le_mul_of_nonneg_left hexp hM₀).trans_eq (by ring))

end Hilbert16.MixedLayers.MixedSepExpansion
