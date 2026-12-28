import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
/-!
# Facts on the dyadic partition of unity
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `t ∈ binOpen p` means `logb 2 t ∈ (p - 1, p + 1)`; `binWeight q t ≠ 0` forces `|logb 2 t - q| < 1`
(`binWeight_eq_zero_of_not_mem`), hence `|p - q| < 2`, i.e. `q ∈ {p - 1, p, p + 1}`. For the range: `2^{q-2} ≤ 2^{p-1}`
and `2^{p+1} ≤ 2^{q+2}` for those `q` (`zpow_le_zpow_right₀`). -/
/-- On the open annulus `p` only the bins `p - 1, p, p + 1` are active, and the enlarged bins of those contain it.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem binWeight_eq_zero_of_far {p q : ℤ} {t : ℝ} (ht : t ∈ binOpen p) (hq : q < p - 1 ∨ p + 1 < q) :
    binWeight q t = 0 := by
  rcases ht with ⟨ht_lo, ht_hi⟩
  have htpos : 0 < t := lt_trans (by positivity) ht_lo
  have hlog_lo : ((p - 1 : ℤ) : ℝ) < Real.logb 2 t := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : 1 < (2 : ℝ)) htpos]
    simpa only [Real.rpow_intCast] using ht_lo
  have hlog_hi : Real.logb 2 t < ((p + 1 : ℤ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : 1 < (2 : ℝ)) htpos]
    simpa only [Real.rpow_intCast] using ht_hi
  rcases hq with hq | hq
  · have hq_int : q + 1 ≤ p - 1 := by omega
    have hq_real : (q : ℝ) + 1 ≤ (p : ℝ) - 1 := by exact_mod_cast hq_int
    have hlog : (q : ℝ) + 1 < Real.logb 2 t := by
      exact lt_of_le_of_lt hq_real (by simpa only [Int.cast_sub, Int.cast_one] using hlog_lo)
    unfold binWeight binBump
    rw [Real.smoothTransition.one_of_one_le (by linarith :
      1 ≤ (Real.logb 2 t - (q : ℝ)) + 1),
      Real.smoothTransition.one_of_one_le (by linarith :
      1 ≤ Real.logb 2 t - (q : ℝ))]
    ring
  · have hq_int : p + 1 ≤ q - 1 := by omega
    have hq_real : (p : ℝ) + 1 ≤ (q : ℝ) - 1 := by exact_mod_cast hq_int
    have hlog : Real.logb 2 t < (q : ℝ) - 1 := by
      exact lt_of_lt_of_le (by simpa only [Int.cast_add, Int.cast_one] using hlog_hi) hq_real
    unfold binWeight binBump
    rw [Real.smoothTransition.zero_of_nonpos (by linarith :
      (Real.logb 2 t - (q : ℝ)) + 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith :
      Real.logb 2 t - (q : ℝ) ≤ 0)]
    ring


end Hilbert16.MixedLayers
