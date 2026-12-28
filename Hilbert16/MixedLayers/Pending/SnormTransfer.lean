import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Coefficient comparison across index sets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. Unfold `snorm`; compare indicator terms at each exponent `d` (`ENNReal.tsum_le_tsum`, then `ENNReal.tsum_mul_left`): if `⇑d ∉ T` or the coefficient of `s` vanishes the left term is `0`; otherwise `⇑d ∈ T'` and `‖cf s ⇑d‖ ≤ K * ‖cf t ⇑d‖` (`cf` at `⇑d` is `MvPowerSeries.coeff d`, `Finsupp.equivFunOnFinite_symm_coe`), so the left term is at most `K *` the right term (`ENNReal.coe_le_coe`, `NNReal.coe_le_coe`, `mul_le_mul_right'`). -/
/-- If every nonzero coefficient of `s` on `T` lies in `T'` and is dominated by that of `t`, then the norms compare. -/
theorem snorm_le_of_coeff_le_of_subset {T T' : Set (Fin n → ℕ)} {w : ℝ≥0} {s t : FastSeries n}
    {K : ℝ≥0} (h : ∀ μ ∈ T, cf s μ ≠ 0 → μ ∈ T' ∧ ‖cf s μ‖ ≤ K * ‖cf t μ‖) :
    snorm T w s ≤ K * snorm T' w t := by
  classical
  unfold snorm
  calc
    (∑' d : Fin n →₀ ℕ, {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
        (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d)
        ≤ ∑' d : Fin n →₀ ℕ, (K : ℝ≥0∞) *
          {d : Fin n →₀ ℕ | ⇑d ∈ T'}.indicator
            (fun d => (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) d := by
      apply ENNReal.tsum_le_tsum
      intro d
      by_cases hd : ⇑d ∈ T
      · by_cases hs : cf s ⇑d = 0
        · have hzero : MvPowerSeries.coeff d s = 0 := by
            simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using hs
          simp [Set.indicator_apply, hd, hzero]
        · obtain ⟨hd', hcoeff⟩ := h (⇑d) hd hs
          have hcoeff' : ‖MvPowerSeries.coeff d s‖₊ ≤
              K * ‖MvPowerSeries.coeff d t‖₊ := by
            apply NNReal.coe_le_coe.mp
            simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using hcoeff
          have hcoeffENN : (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) ≤
              (K : ℝ≥0∞) * (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) := by
            simpa [ENNReal.coe_mul] using (ENNReal.coe_le_coe.mpr hcoeff')
          have hterm :
              (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d ≤
                (K : ℝ≥0∞) *
                  ((‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) := by
            calc
              _ = expWeight w d * (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) := by
                rw [mul_comm]
              _ ≤ expWeight w d *
                  ((K : ℝ≥0∞) * (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞)) :=
                mul_le_mul_right hcoeffENN (expWeight w d)
              _ = _ := by ac_rfl
          simpa [Set.indicator_apply, hd, hd'] using hterm
      · simp [Set.indicator_apply, hd]
    _ = (K : ℝ≥0∞) *
        ∑' d : Fin n →₀ ℕ, {d : Fin n →₀ ℕ | ⇑d ∈ T'}.indicator
          (fun d => (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d) d :=
      ENNReal.tsum_mul_left

end Hilbert16.MixedLayers
