import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormMulStrict
import Hilbert16.MixedLayers.Pending.SnormPow
/-!
# Norm of a strict state substitution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. By definition `coeff d (vcomp f φ) = ∑_{m < |d| + 1} coeff d (f_m * φ ^ m)`, so its norm is at most `∑' m, ‖coeff d (f_m * φ ^ m)‖₊` (`nnnorm_sum_le`, `Finset.sum_le_tsum`/`ENNReal.sum_le_tsum`). Summing over `d` and exchanging (`ENNReal.tsum_comm`) gives `snorm (vcomp f φ) ≤ ∑' m, snorm (f_m * φ ^ m)` on `degLE T (D + 1)` (indicator commutes with the inner tsum: `ENNReal.tsum_mul_right`-free, use `Set.indicator` of a tsum ≤ tsum of indicators). Then `snorm_mul_le_strict` (Pending/SnormMulStrict.lean, `hf m`) and `snorm_pow_le` (Pending/SnormPow.lean) on the lower set `degLE T D` (`isLowerSet_degLE`). -/
/-- Substituting into a state series whose coefficients have no constant term: degree `D + 1` of the result only sees degree `D` of the substituted series. -/
theorem snorm_vcomp_le_strict {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0) {f : StateSeries n}
    (hf : ∀ m, MvPowerSeries.coeff 0 (PowerSeries.coeff m f) = 0) (φ : FastSeries n) (D : ℕ) :
    snorm (degLE T (D + 1)) w (vcomp f φ) ≤
      ∑' m : ℕ, snorm (degLE T (D + 1)) w (PowerSeries.coeff m f) * snorm (degLE T D) w φ ^ m := by
  let Q := degLE T (D + 1)
  have hcoeff (d : Fin n →₀ ℕ) :
      (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) ≤
        ∑' m : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) := by
    rw [show MvPowerSeries.coeff d (vcomp f φ) =
        ∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) by
      simp [vcomp, MvPowerSeries.coeff_apply]]
    calc
      (‖∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
          MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) ≤
          ∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
            (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) := by
        exact_mod_cast (nnnorm_sum_le (Finset.range (additiveFastDegree (⇑d) + 1))
          (fun m => MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)))
      _ ≤ ∑' m : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) :=
        ENNReal.sum_le_tsum _
  have hsum : snorm Q w (vcomp f φ) ≤
      ∑' m : ℕ, snorm Q w (PowerSeries.coeff m f * φ ^ m) := by
    change (∑' d : Fin n →₀ ℕ,
      {d : Fin n →₀ ℕ | ⇑d ∈ Q}.indicator
        (fun d => (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w d) d) ≤
      ∑' m : ℕ, snorm Q w (PowerSeries.coeff m f * φ ^ m)
    calc
      _ ≤ ∑' d : Fin n →₀ ℕ, ∑' m : ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ Q}.indicator
            (fun d => (‖MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) *
              expWeight w d) d := by
        apply ENNReal.tsum_le_tsum
        intro d
        by_cases hd : ⇑d ∈ Q
        · have hd' : d ∈ {e : Fin n →₀ ℕ | ⇑e ∈ Q} := hd
          have hleft :
              {e : Fin n →₀ ℕ | ⇑e ∈ Q}.indicator
                (fun e => (‖MvPowerSeries.coeff e (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w e) d =
                (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w d :=
            Set.indicator_of_mem hd' _
          rw [hleft]
          calc
            (‖MvPowerSeries.coeff d (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w d ≤
                (∑' m : ℕ, (‖MvPowerSeries.coeff d
                  (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞)) * expWeight w d :=
              mul_le_mul_of_nonneg_right (hcoeff d) (by positivity)
            _ = ∑' m : ℕ, (‖MvPowerSeries.coeff d
                (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) * expWeight w d :=
              ENNReal.tsum_mul_right.symm
            _ = ∑' m : ℕ, {e : Fin n →₀ ℕ | ⇑e ∈ Q}.indicator
                (fun e => (‖MvPowerSeries.coeff e (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) *
                  expWeight w e) d := by
              apply tsum_congr
              intro m
              exact (Set.indicator_of_mem hd'
                (fun e => (‖MvPowerSeries.coeff e (PowerSeries.coeff m f * φ ^ m)‖₊ : ℝ≥0∞) *
                  expWeight w e)).symm
        · have hd' : d ∉ {e : Fin n →₀ ℕ | ⇑e ∈ Q} := hd
          have hleft :
              {e : Fin n →₀ ℕ | ⇑e ∈ Q}.indicator
                (fun e => (‖MvPowerSeries.coeff e (vcomp f φ)‖₊ : ℝ≥0∞) * expWeight w e) d = 0 :=
            Set.indicator_of_notMem hd' _
          rw [hleft]
          exact zero_le
      _ = ∑' m : ℕ, snorm Q w (PowerSeries.coeff m f * φ ^ m) := by
        rw [ENNReal.tsum_comm]
        rfl
  refine hsum.trans ?_
  apply ENNReal.tsum_le_tsum
  intro m
  have hmul := snorm_mul_le_strict hT w (hf m) (φ ^ m) D
  have hpow := snorm_pow_le (isLowerSet_degLE hT D) w φ m
  exact hmul.trans (by gcongr)

end Hilbert16.MixedLayers
