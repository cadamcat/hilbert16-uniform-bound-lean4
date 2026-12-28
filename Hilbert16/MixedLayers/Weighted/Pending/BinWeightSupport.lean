import Hilbert16.MixedLayers.Weighted.Bins
/-!
# Facts on the dyadic partition of unity
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem binWeight_eq_zero_of_not_mem (p : ℤ) {t : ℝ} (ht : 0 < t) (h : t ∉ binOpen p) : binWeight p t = 0 := by
  have hout : t ≤ (2 : ℝ) ^ (p - 1) ∨ (2 : ℝ) ^ (p + 1) ≤ t := by
    simpa only [binOpen, Set.mem_Ioo, not_and_or, not_lt] using h
  rcases hout with hout_lower | hout_upper
  · have hlog_lower : Real.logb 2 t ≤ ((p - 1 : ℤ) : ℝ) := by
      have hpower : Real.logb 2 ((2 : ℝ) ^ (p - 1)) = ((p - 1 : ℤ) : ℝ) := by
        rw [← Real.rpow_intCast (2 : ℝ) (p - 1)]
        exact Real.logb_rpow (by norm_num) (by norm_num)
      rw [← hpower]
      exact Real.logb_le_logb_of_le (by norm_num) ht hout_lower
    push_cast at hlog_lower
    have h₁ : Real.logb 2 t - p + 1 ≤ 0 := by linarith
    have h₂ : Real.logb 2 t - p ≤ 0 := by linarith
    unfold binWeight binBump
    rw [Real.smoothTransition.zero_of_nonpos h₁, Real.smoothTransition.zero_of_nonpos h₂]
    simp
  · have hlog_upper : ((p + 1 : ℤ) : ℝ) ≤ Real.logb 2 t := by
      have hpower : Real.logb 2 ((2 : ℝ) ^ (p + 1)) = ((p + 1 : ℤ) : ℝ) := by
        rw [← Real.rpow_intCast (2 : ℝ) (p + 1)]
        exact Real.logb_rpow (by norm_num) (by norm_num)
      rw [← hpower]
      exact Real.logb_le_logb_of_le (by norm_num) (zpow_pos (by norm_num) _) hout_upper
    push_cast at hlog_upper
    have h₁ : 1 ≤ Real.logb 2 t - p + 1 := by linarith
    have h₂ : 1 ≤ Real.logb 2 t - p := by linarith
    unfold binWeight binBump
    rw [Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂]
    simp


end Hilbert16.MixedLayers
