import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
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
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ClockDomain
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.CommonAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalBound
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # An open domain of normal convergence for grouped high remainders -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def highNormalClockDomain (c₀ A δ : ℝ) (σ : ℕ) : Set (ℂ × ℂ) :=
  {p | A < p.1.re ∧ ‖p.1‖ < p.1.re ^ σ ∧
    ‖p.2 - (c₀ : ℂ) * p.1‖ < δ * ‖p.1‖ ∧
    |(p.2 - (c₀ : ℂ) * p.1).re| < δ * p.1.re}

theorem highNormalClockDomain_isOpen (c₀ A δ : ℝ) (σ : ℕ) :
    IsOpen (highNormalClockDomain c₀ A δ σ) := by
  unfold highNormalClockDomain
  simp only [setOf_and]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))))

theorem coefficientBox_isOpen (S : MixedSpec) (A R U : ℝ) :
    IsOpen (mixedCoefficientBox S A R U) := by
  unfold mixedCoefficientBox
  simp only [setOf_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)))

theorem doubled_box_subset_tree_box {S : MixedSpec} (G : MixedTreeCoefficients S) :
    mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) ⊆
      mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
  have hf := mixedRoomFraction_le (mixedRoomData S)
  have hscale (r : ℝ) (hr : 0 < r) :
      2 * (mixedRoomFraction (mixedRoomData S) * r) ≤ 4 * r := by nlinarith
  intro x hx
  exact ⟨hx.1.trans_le (hscale _ G.amplitude_positive),
    hx.2.1.trans_le (hscale _ G.amplitude_positive),
    hx.2.2.1.trans_le (hscale _ G.input_positive),
    hx.2.2.2.trans_le (hscale _ G.parameter_positive)⟩

theorem exists_high_normal_data {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (N ε : ℝ) (σ : ℕ) (hε : 0 < ε) :
    ∃ A δ M : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 ≤ M ∧
      (∀ T : OrderedMixedTree S,
        AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => highTreeTerm T c₀ N q.1 q.2)
          (highNormalClockDomain c₀ A δ σ ×ˢ
            mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
              (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))) ∧
      (∀ (T : OrderedMixedTree S) (p : ℂ × ℂ), p ∈ highNormalClockDomain c₀ A δ σ →
        ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius),
        ‖highTreeTerm T c₀ N p x‖ ≤
          (M * mixedContourBase (mixedRoomData S)) *
            (G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re))) := by
  obtain ⟨Aa, δa, hAa, hδa, hana⟩ :=
    exists_highTreeTerm_analytic_domain G Q hc₀ hrates hfast N
  obtain ⟨⟨T₀, κ₀, δ₀, _, hκ₀, hδ₀, _, _, hhigh⟩, _, _⟩ :=
    mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast
  obtain ⟨L₁, KN, δN, hδN, hb⟩ := hhigh N ε σ hε
  obtain ⟨B, δd, hδd, hdomain⟩ :=
    exists_polynomial_comparable_domain c₀ T₀ κ₀ δ₀ hκ₀ hδ₀ σ
  let A := max Aa (max B L₁)
  let δ := min δa (min δd δN)
  have hδa' : δ ≤ δa := min_le_left _ _
  have hδd' : δ ≤ δd := (min_le_right _ _).trans (min_le_left _ _)
  have hδN' : δ ≤ δN := (min_le_right _ _).trans (min_le_right _ _)
  have hAa' : Aa ≤ A := le_max_left _ _
  have hB' : B ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hL₁' : L₁ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hnorm (p : ℂ × ℂ) (hp : p ∈ highNormalClockDomain c₀ A δ σ)
      {d : ℝ} (hd : δ ≤ d) :
      ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ d * ‖p.1‖ :=
    hp.2.2.1.le.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hreal (p : ℂ × ℂ) (hp : p ∈ highNormalClockDomain c₀ A δ σ)
      {d : ℝ} (hd : δ ≤ d) :
      |(p.2 - (c₀ : ℂ) * p.1).re| ≤ d * p.1.re :=
    hp.2.2.2.le.trans (mul_le_mul_of_nonneg_right hd
      (by linarith [hAa.trans hAa', hp.1]))
  refine ⟨A, δ, max KN 0, hAa.trans hAa', lt_min hδa (lt_min hδd hδN),
    le_max_right _ _, ?_, ?_⟩
  · intro T q hq
    exact hana T q ⟨⟨hAa'.trans_lt hq.1.1,
      hq.1.2.2.1.trans_le (mul_le_mul_of_nonneg_right hδa' (norm_nonneg _))⟩,
      doubled_box_subset_tree_box G hq.2⟩
  · intro T p hp x hx
    apply highTreeTerm_norm_le G T c₀ N ε (max KN 0) (le_max_right _ _) p x hx
    have hdom := hdomain p (hB'.trans hp.1.le) hp.2.1.le (hnorm p hp hδd') (hreal p hp hδd')
    exact (hb T p hdom (hL₁'.trans hp.1.le) hp.2.1.le
      (hnorm p hp hδN') (hreal p hp hδN')).trans (by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right (le_max_left _ _)
        have := one_le_mixedContourBase (mixedRoomData S)
        positivity)

end Hilbert16.MixedLayers.MixedSepExpansion
