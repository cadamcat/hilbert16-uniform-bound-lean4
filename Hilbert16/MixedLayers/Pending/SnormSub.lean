import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Norm of a difference
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. As for sums: `map_sub`, `nnnorm_sub_le`, pointwise bound of the indicator terms, `ENNReal.tsum_add`, `ENNReal.tsum_le_tsum`. -/
/-- The norm of a difference is at most the sum of the norms. -/
theorem snorm_sub_le (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s t : FastSeries n) :
    snorm T w (s - t) ≤ snorm T w s + snorm T w t := by
  unfold snorm
  calc
    (∑' d : Fin n →₀ ℕ,
      {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
        (fun d => (‖MvPowerSeries.coeff d (s - t)‖₊ : ℝ≥0∞) * expWeight w d) d)
        ≤ ∑' d : Fin n →₀ ℕ,
          ({d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
              (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d +
            {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
              (fun d => (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) d) := by
      apply ENNReal.tsum_le_tsum
      intro d
      by_cases hd : (⇑d : Fin n → ℕ) ∈ T
      · have hset : d ∈ {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T} := by
          simpa using hd
        simp only [Set.indicator_of_mem hset]
        rw [map_sub]
        calc
          (‖MvPowerSeries.coeff d s - MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d
              ≤ ((‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) +
                  (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞)) * expWeight w d := by
                gcongr
                exact_mod_cast (nnnorm_sub_le (MvPowerSeries.coeff d s) (MvPowerSeries.coeff d t))
          _ = (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d +
              (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d := by
                rw [add_mul]
      · have hset : d ∉ {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T} := by
          simpa using hd
        rw [Set.indicator_of_notMem hset, Set.indicator_of_notMem hset,
          Set.indicator_of_notMem hset]
        simp
    _ = (∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d) +
        ∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) d := by
      rw [ENNReal.tsum_add]

end Hilbert16.MixedLayers
