import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormAdd
/-!
# Subadditivity of the joint norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. Unfold `jnorm`; `map_add` for `PowerSeries.coeff`, `snorm_add_le` termwise, `add_mul`, `ENNReal.tsum_add`. -/
private theorem snorm_add_le_aux (T : Set (Fin n → ℕ)) (w : ℝ≥0)
    (s t : FastSeries n) :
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
      by_cases hd : (⇑d : Fin n → ℕ) ∈ T
      · simp only [Set.indicator, Set.mem_setOf_eq, hd]
        have hcoeff :
            (‖MvPowerSeries.coeff d (s + t)‖₊ : ℝ≥0∞) ≤
              (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) +
                (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) := by
          rw [map_add]
          change (‖s d + t d‖₊ : ℝ≥0∞) ≤ (‖s d‖₊ : ℝ≥0∞) + (‖t d‖₊ : ℝ≥0∞)
          exact_mod_cast nnnorm_add_le (s d) (t d)
        calc
          (‖MvPowerSeries.coeff d (s + t)‖₊ : ℝ≥0∞) * expWeight w d ≤
              ((‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) +
                (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞)) * expWeight w d :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d +
              (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d := add_mul _ _ _
      · simp [Set.indicator, Set.mem_setOf_eq, hd]
    _ = (∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d) +
        ∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) d := ENNReal.tsum_add

/-- The joint norm of a state series is subadditive. -/
theorem jnorm_add_le (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (f g : StateSeries n) :
    jnorm T w r (f + g) ≤ jnorm T w r f + jnorm T w r g := by
  unfold jnorm
  calc
    (∑' m : ℕ, snorm T w (PowerSeries.coeff m (f + g)) *
        (r : ℝ≥0∞) ^ m) ≤
        ∑' m : ℕ, (snorm T w (PowerSeries.coeff m f) +
          snorm T w (PowerSeries.coeff m g)) * (r : ℝ≥0∞) ^ m := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [map_add]
      exact mul_le_mul_of_nonneg_right (snorm_add_le_aux T w _ _) (by positivity)
    _ = (∑' m : ℕ, snorm T w (PowerSeries.coeff m f) *
          (r : ℝ≥0∞) ^ m) +
        ∑' m : ℕ, snorm T w (PowerSeries.coeff m g) *
          (r : ℝ≥0∞) ^ m := by
      simp only [add_mul]
      exact ENNReal.tsum_add

end Hilbert16.MixedLayers
