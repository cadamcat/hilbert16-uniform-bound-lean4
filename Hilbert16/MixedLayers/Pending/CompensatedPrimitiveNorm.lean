import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormCMul
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Expand jnorm and apply ENNReal.tsum_le_tsum. Degree0 is zero; for m>0 the scalar norm of1/m is at most1, so snorm_C_mul bounds the mth coefficient. The state geometric weights stay unchanged.
Constants: contraction constant1 on the same state radius; no positivity or finiteness hypothesis. -/
theorem jnorm_stateCompensatedPrimitive_le {n : ℕ}
    (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (f : StateSeries n) :
    jnorm T w r (stateCompensatedPrimitive f) ≤ jnorm T w r f := by
  unfold jnorm
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases hm : m = 0
  · subst m
    simp only [stateCompensatedPrimitive, PowerSeries.coeff_mk]
    simp [snorm]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hcoeff :
        PowerSeries.coeff m (stateCompensatedPrimitive f) =
          MvPowerSeries.C (1 / (m : ℂ)) * PowerSeries.coeff m f := by
      simp [stateCompensatedPrimitive, PowerSeries.coeff_mk, hm]
    rw [hcoeff, snorm_C_mul]
    have hscalar : (‖(1 / (m : ℂ))‖₊ : ℝ≥0∞) ≤ 1 := by
      have hmnorm : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast hmpos
      have hmnormpos : 0 < ‖(m : ℂ)‖ := lt_of_lt_of_le zero_lt_one hmnorm
      have hreal : ‖(1 / (m : ℂ))‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_iff₀ hmnormpos]
        simpa using hmnorm
      exact_mod_cast hreal
    calc
      (‖(1 / (m : ℂ))‖₊ : ℝ≥0∞) * snorm T w (PowerSeries.coeff m f) *
          (r : ℝ≥0∞) ^ m =
        (‖(1 / (m : ℂ))‖₊ : ℝ≥0∞) *
          (snorm T w (PowerSeries.coeff m f) * (r : ℝ≥0∞) ^ m) := by ring
      _ ≤ 1 * (snorm T w (PowerSeries.coeff m f) * (r : ℝ≥0∞) ^ m) :=
        mul_le_mul_of_nonneg_right hscalar (by positivity)
      _ = snorm T w (PowerSeries.coeff m f) * (r : ℝ≥0∞) ^ m := by rw [one_mul]

end Hilbert16.MixedLayers
