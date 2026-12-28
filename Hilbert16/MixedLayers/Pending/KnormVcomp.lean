import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.KnormMul
import Hilbert16.MixedLayers.Pending.KnormPow
import Hilbert16.MixedLayers.Pending.SnormAdd
import Hilbert16.MixedLayers.Pending.SnormVcomp
/-!
# Substitution in the joint fiber norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem nnnorm_coeff_vcomp_le_tsum {n : ℕ} (F : StateSeries n) (Φ : FastSeries n)
    (d : Fin n →₀ ℕ) :
    (‖MvPowerSeries.coeff d (vcomp F Φ)‖₊ : ℝ≥0∞) ≤
      ∑' j : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff j F * Φ ^ j)‖₊ : ℝ≥0∞) := by
  classical
  change (‖∑ j ∈ Finset.range (additiveFastDegree (⇑d) + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff j F * Φ ^ j)‖₊ : ℝ≥0∞) ≤ _
  calc
    _ ≤ (∑ j ∈ Finset.range (additiveFastDegree (⇑d) + 1),
        (‖MvPowerSeries.coeff d (PowerSeries.coeff j F * Φ ^ j)‖₊ : ℝ≥0∞)) := by
          exact_mod_cast (nnnorm_sum_le (Finset.range (additiveFastDegree (⇑d) + 1))
            (fun j => MvPowerSeries.coeff d (PowerSeries.coeff j F * Φ ^ j)))
    _ ≤ ∑' j : ℕ, (‖MvPowerSeries.coeff d (PowerSeries.coeff j F * Φ ^ j)‖₊ : ℝ≥0∞) := by
          exact ENNReal.sum_le_tsum _

private theorem coeff_slice_eq_joint {n : ℕ} (s : FastSeries (n + 1)) (m : ℕ)
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (slice m s) =
      MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append (⇑d) (fun _ : Fin 1 => m))) s := by
  simp [slice, ser, cf, MvPowerSeries.coeff_apply]

private theorem knorm_vcomp_tsum_le {n : ℕ} {T : Set (Fin n → ℕ)}
    (w r : ℝ≥0) (F : StateSeries (n + 1)) (Φ : FastSeries (n + 1)) :
    knorm T w r (vcomp F Φ) ≤
      ∑' j : ℕ, knorm T w r (PowerSeries.coeff j F * Φ ^ j) := by
  classical
  let term (m : ℕ) (d : Fin n →₀ ℕ) (s : FastSeries (n + 1)) : ℝ≥0∞ :=
    ({d : Fin n →₀ ℕ | (⇑d : Fin n → ℕ) ∈ T}.indicator
      (fun d => (‖MvPowerSeries.coeff d (slice m s)‖₊ : ℝ≥0∞) * expWeight w d) d) *
        (r : ℝ≥0∞) ^ m
  have hnorm (s : FastSeries (n + 1)) :
      knorm T w r s = ∑' m : ℕ, ∑' d : Fin n →₀ ℕ, term m d s := by
    simp only [knorm, snorm, term]
    apply tsum_congr
    intro m
    exact (ENNReal.tsum_mul_right).symm
  have hpoint (m : ℕ) (d : Fin n →₀ ℕ) :
      term m d (vcomp F Φ) ≤
        ∑' j : ℕ, term m d (PowerSeries.coeff j F * Φ ^ j) := by
    by_cases hTmem : (⇑d : Fin n → ℕ) ∈ T
    · have hmain :
          (‖MvPowerSeries.coeff d (slice m (vcomp F Φ))‖₊ : ℝ≥0∞) *
              (expWeight w d * (r : ℝ≥0∞) ^ m) ≤
            ∑' j : ℕ,
              ((‖MvPowerSeries.coeff d (slice m (PowerSeries.coeff j F * Φ ^ j))‖₊ : ℝ≥0∞) *
                (expWeight w d * (r : ℝ≥0∞) ^ m)) := by
        have hcoeff := nnnorm_coeff_vcomp_le_tsum F Φ
          (Finsupp.equivFunOnFinite.symm (Fin.append (⇑d) (fun _ : Fin 1 => m)))
        rw [← coeff_slice_eq_joint (vcomp F Φ) m d] at hcoeff
        have hcoeff' :
            (‖MvPowerSeries.coeff d (slice m (vcomp F Φ))‖₊ : ℝ≥0∞) ≤
              ∑' j : ℕ,
                (‖MvPowerSeries.coeff d (slice m (PowerSeries.coeff j F * Φ ^ j))‖₊ : ℝ≥0∞) := by
          simpa only [coeff_slice_eq_joint] using hcoeff
        calc
          _ ≤ (∑' j : ℕ,
                (‖MvPowerSeries.coeff d (slice m (PowerSeries.coeff j F * Φ ^ j))‖₊ : ℝ≥0∞)) *
                (expWeight w d * (r : ℝ≥0∞) ^ m) :=
                  mul_le_mul_of_nonneg_right hcoeff' (by positivity)
          _ = ∑' j : ℕ,
                ((‖MvPowerSeries.coeff d (slice m (PowerSeries.coeff j F * Φ ^ j))‖₊ : ℝ≥0∞) *
                  (expWeight w d * (r : ℝ≥0∞) ^ m)) := by
                    rw [ENNReal.tsum_mul_right]
      simpa [term, hTmem, mul_assoc] using hmain
    · simp [term, hTmem]
  calc
    knorm T w r (vcomp F Φ) = ∑' m : ℕ, ∑' d : Fin n →₀ ℕ, term m d (vcomp F Φ) :=
      hnorm _
    _ ≤ ∑' m : ℕ, ∑' d : Fin n →₀ ℕ,
          ∑' j : ℕ, term m d (PowerSeries.coeff j F * Φ ^ j) := by
            apply ENNReal.tsum_le_tsum
            intro m
            apply ENNReal.tsum_le_tsum
            intro d
            exact hpoint m d
    _ = ∑' j : ℕ, ∑' m : ℕ, ∑' d : Fin n →₀ ℕ,
          term m d (PowerSeries.coeff j F * Φ ^ j) := by
            calc
              _ = ∑' m : ℕ, ∑' j : ℕ, ∑' d : Fin n →₀ ℕ,
                    term m d (PowerSeries.coeff j F * Φ ^ j) := by
                      apply tsum_congr
                      intro m
                      exact ENNReal.tsum_comm
              _ = ∑' j : ℕ, ∑' m : ℕ, ∑' d : Fin n →₀ ℕ,
                    term m d (PowerSeries.coeff j F * Φ ^ j) := ENNReal.tsum_comm
    _ = ∑' j : ℕ, knorm T w r (PowerSeries.coeff j F * Φ ^ j) := by
          apply tsum_congr
          intro j
          exact (hnorm (PowerSeries.coeff j F * Φ ^ j)).symm

/- Proof sketch. Mimic `snorm_vcomp_le` (Pending/SnormVcomp.lean). Each joint coefficient of `vcomp F Φ` is the finite sum `∑_{j ≤ |ν|} coeff ν (F_j * Φ ^ j)`, so its absolute value is at most `∑' j, ‖coeff ν (F_j * Φ ^ j)‖₊` (all `j`). Hence `knorm T w r (vcomp F Φ) ≤ ∑' j, knorm T w r (F_j * Φ ^ j)` (`ENNReal.tsum_comm` to exchange the sums over `m`, `κ` and `j`; the indicator of `T` only involves the fast part `κ` of the joint index `Fin.append κ m`). Then `knorm_mul_le hT` and `knorm_pow_le hT`. -/
/-- On a lower set of fast indices, substitution into a state series is bounded by the series of norms. -/
theorem knorm_vcomp_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0)
    (F : StateSeries (n + 1)) (Φ : FastSeries (n + 1)) :
    knorm T w r (vcomp F Φ) ≤
      ∑' j : ℕ, knorm T w r (PowerSeries.coeff j F) * knorm T w r Φ ^ j := by
  calc
    knorm T w r (vcomp F Φ) ≤
        ∑' j : ℕ, knorm T w r (PowerSeries.coeff j F * Φ ^ j) :=
          knorm_vcomp_tsum_le w r F Φ
    _ ≤ ∑' j : ℕ, knorm T w r (PowerSeries.coeff j F) * knorm T w r Φ ^ j := by
          apply ENNReal.tsum_le_tsum
          intro j
          calc
            knorm T w r (PowerSeries.coeff j F * Φ ^ j) ≤
                knorm T w r (PowerSeries.coeff j F) * knorm T w r (Φ ^ j) :=
                  knorm_mul_le hT w r _ _
            _ ≤ knorm T w r (PowerSeries.coeff j F) * knorm T w r Φ ^ j :=
                  mul_le_mul_of_nonneg_left (knorm_pow_le hT w r Φ j) (by positivity)

end Hilbert16.MixedLayers
