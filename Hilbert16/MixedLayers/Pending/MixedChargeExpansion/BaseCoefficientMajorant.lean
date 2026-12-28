import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAggregate
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterCoefficientBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Coefficient majorants on the actual comparable numbering -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def indexCoefficientBound {S : MixedSpec} (c₀ ν : ℝ) (A : ℕ) (D ρ V : ℝ) :
    MixedComparableIndex S c₀ → ℝ
  | none => V
  | some (t, a, q) => if (t : ℝ) = ν ∧ a ≤ A then D / ρ ^ q else 0

def baseCoefficientBound {S : MixedSpec} (c₀ ν : ℝ) (A : ℕ) (D ρ V : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ i, mixedComparableNumbering S c₀ i = n then
    indexCoefficientBound c₀ ν A D ρ V h.choose else 0

theorem baseCoefficientBound_numbering {S : MixedSpec} (c₀ ν : ℝ) (A : ℕ) (D ρ V : ℝ)
    (i : MixedComparableIndex S c₀) :
    baseCoefficientBound (S := S) c₀ ν A D ρ V (mixedComparableNumbering S c₀ i) =
      indexCoefficientBound c₀ ν A D ρ V i := by
  classical
  have hi : ∃ j, mixedComparableNumbering S c₀ j = mixedComparableNumbering S c₀ i := ⟨i,rfl⟩
  simp only [baseCoefficientBound, dif_pos hi]
  rw [numbering_injective c₀ hi.choose_spec]

theorem baseCoefficientBound_nonneg {S : MixedSpec} (c₀ ν : ℝ) (A : ℕ) (D ρ V : ℝ)
    (hD : 0 ≤ D) (hρ : 0 < ρ) (hV : 0 ≤ V) (n : ℕ) :
    0 ≤ baseCoefficientBound (S := S) c₀ ν A D ρ V n := by
  classical
  unfold baseCoefficientBound
  split_ifs with h
  · cases h.choose with
    | none => exact hV
    | some i => rcases i with ⟨t,a,q⟩; dsimp [indexCoefficientBound]; split_ifs <;> positivity
  · exact le_refl _

theorem base_coefficient_slope {S : MixedSpec} (c₀ : ℝ) (n : ℕ) :
    ((mixedComparableComplexRecipe S c₀).monomial n).slope = 0 := by
  classical
  unfold mixedComparableComplexRecipe
  dsimp only
  split_ifs with h
  · cases h.choose with
    | none => rfl
    | some i => rcases i with ⟨t,a,q⟩; rfl
  · rfl

/-- The actual coefficient bound also vanishes on oversized clusters and missing numbers. -/
theorem base_coefficient_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν Hb D ρ : ℝ)
    (hb : ∀ x ∈ coefficientBox4 G, ∀ H : ℂ, ‖H‖ < Hb → ∀ a q : ℕ,
      ‖mixedTreeClusterSum c₀ ν a q x H‖ ≤ D / ρ ^ q)
    (n : ℕ) (hn : ((mixedComparableComplexRecipe S c₀).monomial n).rate 0 +
      c₀ * ((mixedComparableComplexRecipe S c₀).monomial n).rate 1 = ν)
    (z : MixedCoefficientPoint S × ℂ × ℂ) (hz : z.1 ∈ coefficientBox4 G)
    (hH : ‖z.2.2 - (c₀ : ℂ) * z.2.1‖ < Hb) :
    ‖(mixedComparableComplexRecipe S c₀).coefficient n z.1 z.2.1 z.2.2‖ ≤
      baseCoefficientBound (S := S) c₀ ν ⌊2 * ν / S.fastLower⌋₊ D ρ
        (‖(S.stateCenter : ℂ)‖ + 4 * (mixedTreeSize G).inputRadius) n := by
  classical
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = n
  · obtain ⟨i,rfl⟩ := h
    rw [coefficient_numbering, baseCoefficientBound_numbering]
    rw [monomial_numbering] at hn
    cases i with
    | none =>
      change ‖z.1.2.2.1‖ ≤ _
      calc ‖z.1.2.2.1‖ ≤ ‖z.1.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(S.stateCenter : ℂ)‖ :=
          norm_le_norm_sub_add _ _
        _ ≤ _ := by dsimp [indexCoefficientBound]; linarith [hz.2.2.1]
    | some i =>
      rcases i with ⟨t,a,q⟩
      have ht : (t : ℝ) = ν := by simpa [mixedComparableMonomial] using hn
      dsimp only
      by_cases ha : a ≤ ⌊2 * ν / S.fastLower⌋₊
      · simpa only [indexCoefficientBound, ht, ha, and_self, ↓reduceIte] using
          hb z.1 hz (z.2.2 - (c₀ : ℂ) * z.2.1) hH a q
      · have hzero := cluster_sum_eq_zero hc₀ hrates hfast ν a q (by omega)
          z.1 (z.2.2 - (c₀ : ℂ) * z.2.1)
        simp [indexCoefficientBound, ht, ha, hzero]
  · simp [mixedComparableComplexRecipe, baseCoefficientBound, h]

end Hilbert16.MixedLayers.MixedChargeExpansion
