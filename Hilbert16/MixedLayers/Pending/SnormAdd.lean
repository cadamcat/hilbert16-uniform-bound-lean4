import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Norm of a sum
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `MvPowerSeries.coeff_add` (map_add), `nnnorm_add_le`, `add_mul`, `Set.indicator_add`-style pointwise bound, then `ENNReal.tsum_add` and `ENNReal.tsum_le_tsum`. -/
/-- The norm is subadditive. -/
theorem snorm_add_le (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s t : FastSeries n) :
    snorm T w (s + t) ≤ snorm T w s + snorm T w t := by
  unfold snorm
  calc
    (∑' d : Fin n →₀ ℕ,
      {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
        (fun d => (‖MvPowerSeries.coeff d (s + t)‖₊ : ℝ≥0∞) * expWeight w d) d) ≤
      ∑' d : Fin n →₀ ℕ,
        ({d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d +
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) d) := by
      apply ENNReal.tsum_le_tsum
      intro d
      by_cases hd : ⇑d ∈ T
      · simp [Set.indicator, hd]
        have hcoeff : ‖MvPowerSeries.coeff d (s + t)‖₊ ≤
            ‖MvPowerSeries.coeff d s‖₊ + ‖MvPowerSeries.coeff d t‖₊ := by
          rw [map_add]
          exact nnnorm_add_le _ _
        have hcoeff' : (‖MvPowerSeries.coeff d (s + t)‖₊ : ℝ≥0∞) ≤
            (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) +
              (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) := by
          exact_mod_cast hcoeff
        calc
          (‖MvPowerSeries.coeff d (s + t)‖₊ : ℝ≥0∞) * expWeight w d ≤
              ((‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) +
                (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞)) * expWeight w d :=
            mul_le_mul_of_nonneg_right hcoeff' (by positivity)
          _ = (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d +
              (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d := by
            rw [add_mul]
      · simp [hd]
    _ =
      (∑' d : Fin n →₀ ℕ,
        {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d) +
      (∑' d : Fin n →₀ ℕ,
        {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) d) := by
      rw [ENNReal.tsum_add]

end Hilbert16.MixedLayers
