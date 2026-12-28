import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Unfold snorm, expWeight and wderiv. On each active indicator use norm_mul and hω, then hK at that index degree. Sum the pointwise ENNReal inequality and factor the finite constants using ENNReal.tsum_mul_left. Inactive indicators vanish.
Constants: generic diagonal weight with linear degree bound L; K is the supplied scalar radius-loss bound. -/
theorem snorm_wderiv_of_weight_loss {n : ℕ}
    (T : Set (Fin n → ℕ)) (r R L K : ℝ≥0) (ω : (Fin n → ℕ) → ℂ)
    (hω : ∀ μ, ‖ω μ‖ ≤ (L : ℝ) * (additiveFastDegree μ : ℝ))
    (hK : ∀ d : ℕ, (d : ℝ≥0∞) * (r : ℝ≥0∞) ^ d ≤
      (K : ℝ≥0∞) * (R : ℝ≥0∞) ^ d) (f : FastSeries n) :
    snorm T r (wderiv ω f) ≤ (L : ℝ≥0∞) * (K : ℝ≥0∞) * snorm T R f := by
  unfold snorm
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro d
  by_cases hd : (⇑d : Fin n → ℕ) ∈ T
  · simp only [Set.indicator, Set.mem_setOf_eq, hd]
    simp only [wderiv, MvPowerSeries.coeff_apply]
    let q := additiveFastDegree (⇑d : Fin n → ℕ)
    have hωNN : ‖ω (⇑d : Fin n → ℕ)‖₊ ≤ L * q := by
      exact_mod_cast hω (⇑d : Fin n → ℕ)
    have hωE : (‖ω (⇑d : Fin n → ℕ)‖₊ : ℝ≥0∞) ≤
        (L : ℝ≥0∞) * (q : ℝ≥0∞) := by
      exact_mod_cast hωNN
    calc
      (‖ω (⇑d : Fin n → ℕ) * MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) *
          (r : ℝ≥0∞) ^ q =
          (‖ω (⇑d : Fin n → ℕ)‖₊ : ℝ≥0∞) *
            (‖MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ q := by
              simp [ENNReal.coe_mul]
      _ ≤ ((L : ℝ≥0∞) * (q : ℝ≥0∞)) *
          (‖MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ q := by
            gcongr
      _ = (L : ℝ≥0∞) * (q : ℝ≥0∞) *
          (r : ℝ≥0∞) ^ q * (‖MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) := by ac_rfl
      _ = (L : ℝ≥0∞) * ((q : ℝ≥0∞) * (r : ℝ≥0∞) ^ q) *
          (‖MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) := by ac_rfl
      _ ≤ (L : ℝ≥0∞) * ((K : ℝ≥0∞) * (R : ℝ≥0∞) ^ q) *
          (‖MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hK q) (by positivity)) (by positivity)
      _ = (L : ℝ≥0∞) * (K : ℝ≥0∞) *
          (R : ℝ≥0∞) ^ q * (‖MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) := by ac_rfl
      _ = (L : ℝ≥0∞) * (K : ℝ≥0∞) *
          ((‖MvPowerSeries.coeff d f‖₊ : ℝ≥0∞) * (R : ℝ≥0∞) ^ q) := by ac_rfl
  · simp [Set.indicator, Set.mem_setOf_eq, hd]

end Hilbert16.MixedLayers
