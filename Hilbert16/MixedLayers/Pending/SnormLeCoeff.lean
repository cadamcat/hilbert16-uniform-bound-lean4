import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Coefficientwise comparison
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. Pointwise: for `⇑d ∈ T`, `‖coeff d s‖₊ ≤ K * ‖coeff d t‖₊` (from `h ⇑d`, `cf`, `Finsupp.equivFunOnFinite_symm_coe`, `NNReal.coe_le_coe`), so the indicator term of `s` is at most `K` times that of `t`; then `ENNReal.tsum_mul_left` and `ENNReal.tsum_le_tsum`. -/
/-- A coefficientwise bound gives a norm bound. -/
theorem snorm_le_of_coeff_le {T : Set (Fin n → ℕ)} {w : ℝ≥0} {s t : FastSeries n} {K : ℝ≥0}
    (h : ∀ μ ∈ T, ‖cf s μ‖ ≤ K * ‖cf t μ‖) : snorm T w s ≤ K * snorm T w t := by
  unfold snorm
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro d
  by_cases hd : (⇑d : Fin n → ℕ) ∈ T
  · simp [hd]
    have hcoeffNN : ‖cf s (⇑d)‖₊ ≤ K * ‖cf t (⇑d)‖₊ := by
      exact_mod_cast h (⇑d) hd
    have hcoeffNN' : ‖MvPowerSeries.coeff d s‖₊ ≤ K * ‖MvPowerSeries.coeff d t‖₊ := by
      simpa [cf] using hcoeffNN
    have hcoeff : (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) ≤
        (K : ℝ≥0∞) * (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) := by
      exact_mod_cast hcoeffNN'
    calc
      (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d ≤
          ((K : ℝ≥0∞) * (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞)) * expWeight w d :=
        mul_le_mul_of_nonneg_right hcoeff zero_le
      _ = (K : ℝ≥0∞) * ((‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) := by
        rw [mul_assoc]
  · simp [hd]

end Hilbert16.MixedLayers
