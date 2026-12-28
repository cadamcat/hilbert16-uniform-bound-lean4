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
# Substitution minus its constant row in the joint fiber norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem coeff_vcomp_sub_const (F : StateSeries (n + 1)) (Φ : FastSeries (n + 1))
    (ν : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff ν (vcomp F Φ - PowerSeries.coeff 0 F) =
      ∑ j ∈ Finset.range (additiveFastDegree (⇑ν)),
        MvPowerSeries.coeff ν (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)) := by
  change
    (∑ j ∈ Finset.range (additiveFastDegree (⇑ν) + 1),
      MvPowerSeries.coeff ν (PowerSeries.coeff j F * Φ ^ j)) -
      MvPowerSeries.coeff ν (PowerSeries.coeff 0 F) = _
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  exact add_sub_cancel_right _ _

private theorem nnnorm_coeff_vcomp_sub_const_le (F : StateSeries (n + 1))
    (Φ : FastSeries (n + 1)) (ν : Fin (n + 1) →₀ ℕ) :
    (‖MvPowerSeries.coeff ν (vcomp F Φ - PowerSeries.coeff 0 F)‖₊ : ℝ≥0∞) ≤
      ∑' j : ℕ, (‖MvPowerSeries.coeff ν
        (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))‖₊ : ℝ≥0∞) := by
  rw [coeff_vcomp_sub_const]
  calc
    (‖∑ j ∈ Finset.range (additiveFastDegree (⇑ν)),
        MvPowerSeries.coeff ν (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))‖₊ : ℝ≥0∞) ≤
        ∑ j ∈ Finset.range (additiveFastDegree (⇑ν)),
          (‖MvPowerSeries.coeff ν
            (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))‖₊ : ℝ≥0∞) := by
      exact_mod_cast (nnnorm_sum_le (Finset.range (additiveFastDegree (⇑ν)))
        fun j => MvPowerSeries.coeff ν (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))
    _ ≤ ∑' j : ℕ, (‖MvPowerSeries.coeff ν
        (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))‖₊ : ℝ≥0∞) :=
      ENNReal.sum_le_tsum _

private theorem snorm_slice_vcomp_sub_const_le {T : Set (Fin n → ℕ)} (w : ℝ≥0)
    (F : StateSeries (n + 1)) (Φ : FastSeries (n + 1)) (m : ℕ) :
    snorm T w (slice m (vcomp F Φ - PowerSeries.coeff 0 F)) ≤
      ∑' j : ℕ, snorm T w
        (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))) := by
  classical
  unfold snorm
  calc
    ∑' d : Fin n →₀ ℕ,
        {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖MvPowerSeries.coeff d
            (slice m (vcomp F Φ - PowerSeries.coeff 0 F))‖₊ : ℝ≥0∞) * expWeight w d) d
      ≤ ∑' d : Fin n →₀ ℕ, ∑' j : ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d
              (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))‖₊ : ℝ≥0∞) *
                expWeight w d) d := by
        apply ENNReal.tsum_le_tsum
        intro d
        by_cases hd : ⇑d ∈ T
        · let ν : Fin (n + 1) →₀ ℕ :=
            Finsupp.equivFunOnFinite.symm
              (Fin.append (⇑d) (fun _ : Fin 1 => m))
          have hcoeff :
              (‖MvPowerSeries.coeff d
                (slice m (vcomp F Φ - PowerSeries.coeff 0 F))‖₊ : ℝ≥0∞) ≤
                ∑' j : ℕ, (‖MvPowerSeries.coeff d
                  (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))‖₊ : ℝ≥0∞) := by
            simpa [ν, slice, ser, cf, MvPowerSeries.coeff_apply] using
              (nnnorm_coeff_vcomp_sub_const_le F Φ ν)
          have hweighted :
              (‖MvPowerSeries.coeff d
                (slice m (vcomp F Φ - PowerSeries.coeff 0 F))‖₊ : ℝ≥0∞) * expWeight w d ≤
                (∑' j : ℕ, (‖MvPowerSeries.coeff d
                  (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))‖₊ : ℝ≥0∞)) *
                  expWeight w d :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos hd]
          calc
            _ ≤ (∑' j : ℕ, (‖MvPowerSeries.coeff d
                (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))‖₊ : ℝ≥0∞)) *
                  expWeight w d := hweighted
            _ = ∑' j : ℕ, (‖MvPowerSeries.coeff d
                  (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))‖₊ : ℝ≥0∞) *
                  expWeight w d := (ENNReal.tsum_mul_right).symm
        · simp [Set.indicator, hd]
    _ = ∑' j : ℕ, ∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖MvPowerSeries.coeff d
              (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))‖₊ : ℝ≥0∞) *
                expWeight w d) d := ENNReal.tsum_comm
    _ = ∑' j : ℕ, snorm T w
          (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))) := rfl

private theorem knorm_vcomp_sub_rows_le {T : Set (Fin n → ℕ)} (w r : ℝ≥0)
    (F : StateSeries (n + 1)) (Φ : FastSeries (n + 1)) :
    knorm T w r (vcomp F Φ - PowerSeries.coeff 0 F) ≤
      ∑' j : ℕ, knorm T w r (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)) := by
  change (∑' m : ℕ,
      snorm T w (slice m (vcomp F Φ - PowerSeries.coeff 0 F)) * (r : ℝ≥0∞) ^ m) ≤
    ∑' j : ℕ, ∑' m : ℕ,
      snorm T w (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))) * (r : ℝ≥0∞) ^ m
  calc
    _ ≤ ∑' m : ℕ,
        (∑' j : ℕ, snorm T w
          (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)))) *
          (r : ℝ≥0∞) ^ m := by
      apply ENNReal.tsum_le_tsum
      intro m
      exact mul_le_mul_of_nonneg_right (snorm_slice_vcomp_sub_const_le w F Φ m) (by positivity)
    _ = ∑' m : ℕ, ∑' j : ℕ,
        snorm T w (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))) *
          (r : ℝ≥0∞) ^ m := by
      congr 1
      funext m
      exact (ENNReal.tsum_mul_right).symm
    _ = ∑' j : ℕ, ∑' m : ℕ,
        snorm T w (slice m (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1))) *
          (r : ℝ≥0∞) ^ m := ENNReal.tsum_comm
    _ = ∑' j : ℕ, knorm T w r (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)) := rfl

/- Proof sketch. As `knorm_vcomp_le`: the `j = 0` term of `vcomp F Φ` at every joint index `ν` is `coeff ν (F_0 * Φ ^ 0) = coeff ν F_0` (the range `|ν| + 1` always contains `0`), so `vcomp F Φ - F_0` has coefficients `∑_{1 ≤ j ≤ |ν|} coeff ν (F_j * Φ ^ j)` (`Finset.sum_range_succ'`), bounded by `∑' j, ‖coeff ν (F_(j+1) * Φ ^ (j+1))‖₊`; then `knorm_mul_le hT`, `knorm_pow_le hT`. -/
/-- On a lower set, substitution minus the constant state row is bounded by the series of the higher rows. -/
theorem knorm_vcomp_sub_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0)
    (F : StateSeries (n + 1)) (Φ : FastSeries (n + 1)) :
    knorm T w r (vcomp F Φ - PowerSeries.coeff 0 F) ≤
      ∑' j : ℕ, knorm T w r (PowerSeries.coeff (j + 1) F) * knorm T w r Φ ^ (j + 1) := by
  calc
    knorm T w r (vcomp F Φ - PowerSeries.coeff 0 F) ≤
        ∑' j : ℕ, knorm T w r (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)) :=
      knorm_vcomp_sub_rows_le w r F Φ
    _ ≤ ∑' j : ℕ, knorm T w r (PowerSeries.coeff (j + 1) F) *
          knorm T w r Φ ^ (j + 1) := by
      apply ENNReal.tsum_le_tsum
      intro j
      calc
        knorm T w r (PowerSeries.coeff (j + 1) F * Φ ^ (j + 1)) ≤
            knorm T w r (PowerSeries.coeff (j + 1) F) *
              knorm T w r (Φ ^ (j + 1)) := knorm_mul_le hT w r _ _
        _ ≤ knorm T w r (PowerSeries.coeff (j + 1) F) *
              knorm T w r Φ ^ (j + 1) :=
          mul_le_mul_of_nonneg_left (knorm_pow_le hT w r Φ (j + 1)) (by positivity)

end Hilbert16.MixedLayers
