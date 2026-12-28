import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.ConeConvolution
import Hilbert16.MixedLayers.Pending.ContourConvSplit
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The sorted-cost estimates of the ordered convolutions

Source: `08-mixed.tex:345–452,489–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Comparable domains shrink as the threshold and the slope grow and the ratio radius decreases. -/
theorem mixedComparableDomain_mono {c₀ T T' κ κ' δ δ' : ℝ} (hT : T ≤ T') (h1 : 1 ≤ T') (hκ : κ ≤ κ') (hδ : δ' ≤ δ) :
    mixedComparableDomain c₀ T' κ' δ' ⊆ mixedComparableDomain c₀ T κ δ := by
  rintro p ⟨⟨hT', hκ'⟩, hr, hd⟩
  have hre : 1 < p.1.re := lt_of_le_of_lt h1 hT'
  have hlog : 0 ≤ Real.log ‖p.1‖ :=
    Real.log_nonneg (le_trans hre.le (Complex.re_le_norm p.1))
  refine ⟨⟨lt_of_le_of_lt hT hT', lt_of_le_of_lt (mul_le_mul_of_nonneg_right hκ hlog) hκ'⟩, lt_of_lt_of_le hr hδ,
    lt_of_lt_of_le hd (mul_le_mul_of_nonneg_right hδ (by linarith))⟩

/-- The sorted-cost bound of the ordered convolutions. -/
theorem mixed_contour_conv (D : MixedRoomData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      ∃ T₀ κ₀ δ₀ : ℝ, 1 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧ 2 * δ₀ ≤ c₀ ∧
        ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1‖ ≤
            K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ) :=
  mixed_contour_conv_split D

end Hilbert16.MixedLayers
