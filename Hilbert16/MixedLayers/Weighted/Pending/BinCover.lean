import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
/-!
# Facts on the dyadic partition of unity
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `p := ⌊logb 2 t⌋`: then `p ≤ logb 2 t < p + 1`, so `2^{p-1} < t < 2^{p+1}`. -/
/-- Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem exists_mem_binOpen {t : ℝ} (ht : 0 < t) : ∃ p : ℤ, t ∈ binOpen p := by
  let p : ℤ := ⌊Real.logb 2 t⌋
  have hp_le : (p : ℝ) ≤ Real.logb 2 t := by
    dsimp [p]
    exact Int.floor_le _
  have hlt_p : Real.logb 2 t < (p : ℝ) + 1 := by
    dsimp [p]
    exact Int.lt_floor_add_one _
  refine ⟨p, ?_⟩
  rw [binOpen, Set.mem_Ioo]
  constructor
  · have hlog : (p : ℝ) - 1 < Real.logb 2 t := by linarith
    have hpow := (Real.lt_logb_iff_rpow_lt (by norm_num : 1 < (2 : ℝ)) ht).mp hlog
    simpa only [← Real.rpow_intCast, Int.cast_sub, Int.cast_one] using hpow
  · have hlog : Real.logb 2 t < (p : ℝ) + 1 := hlt_p
    have hpow := (Real.logb_lt_iff_lt_rpow (by norm_num : 1 < (2 : ℝ)) ht).mp hlog
    simpa only [← Real.rpow_intCast, Int.cast_add, Int.cast_one] using hpow


end Hilbert16.MixedLayers
