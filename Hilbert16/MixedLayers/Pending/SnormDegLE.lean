import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Norms from degree truncations
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `ENNReal.tsum_le_of_sum_range_le`-type argument: for every finset `F` of exponents take `D` larger than every degree in `F` (`Finset.sup`); then the indicator terms on `T` and on `degLE T D` agree on `F`, so `∑ d ∈ F, (term on T) = ∑ d ∈ F, (term on degLE T D) ≤ snorm (degLE T D) w s ≤ C` (`ENNReal.sum_le_tsum`). Conclude with `ENNReal.tsum_le_of_sum_le`-style lemma (`ENNReal.tsum_eq_iSup_sum`, `iSup_le`). -/
/-- A bound for every degree truncation bounds the norm. -/
theorem snorm_le_of_degLE {T : Set (Fin n → ℕ)} {w : ℝ≥0} {s : FastSeries n} {C : ℝ≥0∞}
    (h : ∀ D, snorm (degLE T D) w s ≤ C) : snorm T w s ≤ C := by
  unfold snorm
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let D : ℕ := F.sup (fun d : Fin n →₀ ℕ => additiveFastDegree (⇑d))
  have hdeg {d : Fin n →₀ ℕ} (hd : d ∈ F) : additiveFastDegree (⇑d) ≤ D := by
    exact Finset.le_sup (f := fun d : Fin n →₀ ℕ => additiveFastDegree (⇑d)) hd
  calc
    (∑ d ∈ F, {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
        (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d)
        = ∑ d ∈ F, {d : Fin n →₀ ℕ | ⇑d ∈ degLE T D}.indicator
          (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hmem : (⇑d ∈ T) ↔ ⇑d ∈ degLE T D := by
        simp [degLE, hdeg hd]
      by_cases hdT : (⇑d ∈ T)
      · have hdD : ⇑d ∈ degLE T D := hmem.mp hdT
        simp [hdT, hdD]
      · have hdD : ⇑d ∉ degLE T D := fun hD => hdT (hmem.mpr hD)
        simp [hdT, hdD]
    _ ≤ ∑' d : Fin n →₀ ℕ, {d : Fin n →₀ ℕ | ⇑d ∈ degLE T D}.indicator
        (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d :=
      ENNReal.sum_le_tsum F
    _ = snorm (degLE T D) w s := rfl
    _ ≤ C := h D

end Hilbert16.MixedLayers
