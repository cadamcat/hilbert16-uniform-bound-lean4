import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormMul
import Hilbert16.MixedLayers.Pending.SnormPow
/-!
# Norm of a state substitution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. As `snorm_vcomp_le_strict` without the degree shift: `coeff d (vcomp f φ) = ∑_{m < |d| + 1} coeff d (f_m * φ ^ m)`, `nnnorm_sum_le`, finite sum ≤ tsum, exchange the sums (`ENNReal.tsum_comm`), then `snorm_mul_le` (Pending/SnormMul.lean) and `snorm_pow_le` (Pending/SnormPow.lean). -/
/-- The norm of a state substitution is bounded by the substituted state series of norms. -/
theorem snorm_vcomp_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0) (f : StateSeries n)
    (φ : FastSeries n) :
    snorm T w (vcomp f φ) ≤ ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * snorm T w φ ^ m := by
  let term : ℕ → (Fin n →₀ ℕ) → ℝ≥0∞ := fun m d =>
    {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
      (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) *
        expWeight w d) d
  have hcoeff (d : Fin n →₀ ℕ) :
      (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) ≤
        ∑' m : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) := by
    change (‖(vcomp f φ) d‖₊ : ℝ≥0∞) ≤ _
    simp only [vcomp]
    calc
      (‖∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) ≤
          ∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
            (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) := by
              exact_mod_cast (nnnorm_sum_le _ _)
      _ ≤ ∑' m : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) :=
        ENNReal.sum_le_tsum _
  have hterm (d : Fin n →₀ ℕ) :
      {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w d) d ≤
        ∑' m : ℕ, term m d := by
    by_cases hd : ⇑d ∈ T
    · have hd' : d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
      simp only [Set.indicator_of_mem hd', term]
      calc
        (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w d ≤
            (∑' m : ℕ,
              (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞)) *
                expWeight w d := by
                  exact mul_le_mul_left (hcoeff d) _
        _ = ∑' m : ℕ,
              (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) *
                expWeight w d := by
                  rw [ENNReal.tsum_mul_right]
    · simp [term, hd]
  calc
    snorm T w (vcomp f φ) ≤ ∑' d : Fin n →₀ ℕ, ∑' m : ℕ, term m d := by
      unfold snorm
      exact ENNReal.tsum_le_tsum hterm
    _ = ∑' m : ℕ, ∑' d : Fin n →₀ ℕ, term m d := ENNReal.tsum_comm
    _ = ∑' m : ℕ, snorm T w (PowerSeries.coeff m f * φ ^ m) := by
      simp [snorm, term]
    _ ≤ ∑' m : ℕ,
          snorm T w (PowerSeries.coeff m f) * snorm T w (φ ^ m) :=
      ENNReal.tsum_le_tsum fun m => snorm_mul_le hT w _ _
    _ ≤ ∑' m : ℕ, snorm T w (PowerSeries.coeff m f) * snorm T w φ ^ m :=
      ENNReal.tsum_le_tsum fun m =>
        mul_le_mul_right (snorm_pow_le hT w φ m) _

end Hilbert16.MixedLayers
