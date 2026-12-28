import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
/-!
# Facts on the dyadic partition of unity
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem binOpen_subset_binRange {p q : ℤ} (hq : p - 1 ≤ q ∧ q ≤ p + 1) : binOpen p ⊆ binRange q := by
  intro t ht
  rcases ht with ⟨ht_lower, ht_upper⟩
  change (2 : ℝ) ^ (q - 2) ≤ t ∧ t ≤ (2 : ℝ) ^ (q + 2)
  constructor
  · have h_exp : q - 2 ≤ p - 1 := by omega
    exact le_trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h_exp)
      ht_lower.le
  · have h_exp : p + 1 ≤ q + 2 := by omega
    exact le_trans ht_upper.le
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h_exp)


end Hilbert16.MixedLayers
