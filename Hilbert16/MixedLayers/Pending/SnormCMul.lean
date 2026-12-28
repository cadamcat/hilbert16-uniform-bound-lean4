import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Norm of a constant multiple
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `MvPowerSeries.coeff_C_mul`, `nnnorm_mul`, `ENNReal.coe_mul`, `Set.indicator_const_mul`-style rewriting, `ENNReal.tsum_mul_left`. -/
/-- Multiplying by a constant scales the norm. -/
theorem snorm_C_mul (T : Set (Fin n → ℕ)) (w : ℝ≥0) (a : ℂ) (s : FastSeries n) :
    snorm T w (MvPowerSeries.C a * s) = ‖a‖₊ * snorm T w s := by
  rw [snorm, snorm]
  calc
    _ = ∑' d : Fin n →₀ ℕ,
        (‖a‖₊ : ℝ≥0∞) *
          ({d : Fin n →₀ ℕ | (d : Fin n → ℕ) ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d) := by
      apply tsum_congr
      intro d
      by_cases hd : (d : Fin n → ℕ) ∈ T <;>
        simp [hd, MvPowerSeries.coeff_C_mul, nnnorm_mul, ENNReal.coe_mul, mul_assoc]
    _ = (‖a‖₊ : ℝ≥0∞) *
        ∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | (d : Fin n → ℕ) ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d :=
      ENNReal.tsum_mul_left

end Hilbert16.MixedLayers
