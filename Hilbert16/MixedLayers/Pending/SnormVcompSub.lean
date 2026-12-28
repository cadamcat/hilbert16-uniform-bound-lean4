import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormPow
import Hilbert16.MixedLayers.Pending.SnormVcomp
/-!
# Substitution minus its constant row
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private def snormTerm {T : Set (Fin n → ℕ)} (w : ℝ≥0) (s : FastSeries n)
    (d : Fin n →₀ ℕ) : ℝ≥0∞ :=
  {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
    (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d

private theorem snorm_mul_le_clean {T : Set (Fin n → ℕ)} (hT : IsLowerSet T)
    (w : ℝ≥0) (s t : FastSeries n) :
    snorm T w (s * t) ≤ snorm T w s * snorm T w t := by
  classical
  let term : FastSeries n → (Fin n →₀ ℕ) → ℝ≥0∞ := snormTerm (T := T) w
  have hcoeff (d : Fin n →₀ ℕ) :
      (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
            (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞) := by
    have hnn : ‖MvPowerSeries.coeff d (s * t)‖₊ ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          ‖MvPowerSeries.coeff p.1 s * MvPowerSeries.coeff p.2 t‖₊ := by
      rw [MvPowerSeries.coeff_mul]
      exact nnnorm_sum_le _ _
    calc
      (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) ≤
          ↑(∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            ‖MvPowerSeries.coeff p.1 s * MvPowerSeries.coeff p.2 t‖₊) :=
        ENNReal.coe_le_coe.mpr hnn
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
              (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞) := by
        simp [nnnorm_mul, ENNReal.coe_mul]
  have hterm (d : Fin n →₀ ℕ) :
      term (s * t) d ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, term s p.1 * term t p.2 := by
    by_cases hd : ⇑d ∈ T
    · have hd' : d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
      change {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
        (fun d => (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d) d ≤ _
      rw [Set.indicator_apply, if_pos hd']
      calc
        (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d ≤
            (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
                (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞)) * expWeight w d := by
          gcongr
          exact hcoeff d
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              ((‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
                (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞)) * expWeight w d := by
          rw [Finset.sum_mul]
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, term s p.1 * term t p.2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hpadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1le : (⇑p.1 : Fin n → ℕ) ≤ ⇑d := by
            intro i
            have heq := congrArg (fun x : Fin n →₀ ℕ => x i) hpadd
            have heq' : p.1 i + p.2 i = d i := by simpa using heq
            rw [← heq']
            exact Nat.le_add_right _ _
          have hp2le : (⇑p.2 : Fin n → ℕ) ≤ ⇑d := by
            intro i
            have heq := congrArg (fun x : Fin n →₀ ℕ => x i) hpadd
            have heq' : p.1 i + p.2 i = d i := by simpa using heq
            rw [← heq']
            exact Nat.le_add_left _ _
          have hp1T : (⇑p.1 : Fin n → ℕ) ∈ T := hT hp1le hd
          have hp2T : (⇑p.2 : Fin n → ℕ) ∈ T := hT hp2le hd
          have hp1T' : p.1 ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hp1T
          have hp2T' : p.2 ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hp2T
          have hweight : expWeight w d = expWeight w p.1 * expWeight w p.2 := by
            simp only [expWeight]
            rw [← hpadd]
            simp [additiveFastDegree, Finset.sum_add_distrib, pow_add]
          simp only [term, snormTerm, Set.indicator_apply, if_pos hp1T', if_pos hp2T']
          rw [hweight]
          exact le_of_eq (by ring)
    · simp [term, snormTerm, hd]
  have hcauchy :
      (∑' d : Fin n →₀ ℕ, term s d) * (∑' d : Fin n →₀ ℕ, term t d) =
        ∑' d : Fin n →₀ ℕ,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, term s p.1 * term t p.2 := by
    calc
      (∑' d : Fin n →₀ ℕ, term s d) * (∑' d : Fin n →₀ ℕ, term t d) =
          ∑' d : Fin n →₀ ℕ, ∑' e : Fin n →₀ ℕ, term s d * term t e := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun d => ?_
        exact (ENNReal.tsum_mul_left).symm
      _ = ∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ), term s p.1 * term t p.2 :=
        ENNReal.tsum_prod.symm
      _ = ∑' q : Σ d : Fin n →₀ ℕ,
            ↥(Finset.HasAntidiagonal.antidiagonal d),
            term s q.2.1.1 * term t q.2.1.2 := by
        exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => term s p.1 * term t p.2)).symm
      _ = ∑' d : Fin n →₀ ℕ, ∑' p : ↥(Finset.HasAntidiagonal.antidiagonal d),
            term s p.1.1 * term t p.1.2 := by
        exact ENNReal.tsum_sigma
          (fun d (p : ↥(Finset.HasAntidiagonal.antidiagonal d)) =>
            term s p.1.1 * term t p.1.2)
      _ = ∑' d : Fin n →₀ ℕ,
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, term s p.1 * term t p.2 := by
        congr 1
        funext d
        rw [← Finset.sum_coe_sort, ← tsum_fintype (L := .unconditional _)]
  unfold snorm
  change (∑' d : Fin n →₀ ℕ, term (s * t) d) ≤
    (∑' d : Fin n →₀ ℕ, term s d) * (∑' d : Fin n →₀ ℕ, term t d)
  calc
    (∑' d : Fin n →₀ ℕ, term (s * t) d) ≤
        ∑' d : Fin n →₀ ℕ,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, term s p.1 * term t p.2 :=
      ENNReal.tsum_le_tsum hterm
    _ = (∑' d : Fin n →₀ ℕ, term s d) * (∑' d : Fin n →₀ ℕ, term t d) := hcauchy.symm

private theorem snorm_one_le_clean {T : Set (Fin n → ℕ)} (w : ℝ≥0) :
    snorm T w (1 : FastSeries n) ≤ 1 := by
  classical
  let term : (Fin n →₀ ℕ) → ℝ≥0∞ := snormTerm (T := T) w (1 : FastSeries n)
  have hterm (d : Fin n →₀ ℕ) : term d ≤ if d = 0 then 1 else 0 := by
    by_cases hd : d = 0
    · subst d
      simp [term, snormTerm, expWeight, additiveFastDegree, MvPowerSeries.coeff_one,
        Set.indicator_apply]
      split_ifs <;> norm_num
    · simp [term, snormTerm, hd, MvPowerSeries.coeff_one]
  unfold snorm
  change (∑' d : Fin n →₀ ℕ, term d) ≤ 1
  calc
    (∑' d : Fin n →₀ ℕ, term d) ≤ ∑' d : Fin n →₀ ℕ, if d = 0 then 1 else 0 :=
      ENNReal.tsum_le_tsum hterm
    _ = 1 := by simp

private theorem snorm_pow_le_clean {T : Set (Fin n → ℕ)} (hT : IsLowerSet T)
    (w : ℝ≥0) (s : FastSeries n) (j : ℕ) :
    snorm T w (s ^ j) ≤ snorm T w s ^ j := by
  induction j with
  | zero => simpa using snorm_one_le_clean (T := T) w
  | succ j ih =>
      simp only [pow_succ]
      calc
        snorm T w (s ^ j * s) ≤ snorm T w (s ^ j) * snorm T w s :=
          snorm_mul_le_clean hT w _ _
        _ ≤ snorm T w s ^ j * snorm T w s := by gcongr

private theorem coeff_vcomp_sub_nnnorm_le_tsum {f : StateSeries n} {φ : FastSeries n}
    (d : Fin n →₀ ℕ) :
    (‖MvPowerSeries.coeff d (vcomp f φ - PowerSeries.coeff 0 f)‖₊ : ℝ≥0∞) ≤
      ∑' m : ℕ, (‖MvPowerSeries.coeff d
        (PowerSeries.coeff (m + 1) f * φ ^ (m + 1))‖₊ : ℝ≥0∞) := by
  classical
  let q : ℕ → ℂ := fun m =>
    MvPowerSeries.coeff d (PowerSeries.coeff (m + 1) f * φ ^ (m + 1))
  have hcoeff : MvPowerSeries.coeff d (vcomp f φ - PowerSeries.coeff 0 f) =
      ∑ m ∈ Finset.range (additiveFastDegree (⇑d)), q m := by
    rw [map_sub, MvPowerSeries.coeff_apply, vcomp, Finset.sum_range_succ']
    simp [q, pow_zero, MvPowerSeries.coeff_apply, add_sub_cancel_right]
  rw [hcoeff]
  calc
    (‖∑ m ∈ Finset.range (additiveFastDegree (⇑d)), q m‖₊ : ℝ≥0∞)
        ≤ ↑(∑ m ∈ Finset.range (additiveFastDegree (⇑d)), ‖q m‖₊) :=
          ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)
    _ = ∑ m ∈ Finset.range (additiveFastDegree (⇑d)), (‖q m‖₊ : ℝ≥0∞) := by simp
    _ ≤ ∑' m : ℕ, (‖q m‖₊ : ℝ≥0∞) := ENNReal.sum_le_tsum _

/- Proof sketch. As `snorm_vcomp_le` (Pending/SnormVcomp.lean): at every exponent `d` the `m = 0` term of `vcomp f φ` is `coeff d (f_0 * φ ^ 0) = coeff d f_0` (`range (|d| + 1)` contains `0`), so the coefficients of `vcomp f φ - f_0` are `∑_{1 ≤ m ≤ |d|} coeff d (f_m * φ ^ m)` (`Finset.sum_range_succ'`); bound by the full series over `m ≥ 1`, exchange sums (`ENNReal.tsum_comm`), `snorm_mul_le hT`, `snorm_pow_le hT`. -/
/-- On a lower set, substitution minus the constant state row is bounded by the series of the higher rows. -/
theorem snorm_vcomp_sub_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0) (f : StateSeries n)
    (φ : FastSeries n) :
    snorm T w (vcomp f φ - PowerSeries.coeff 0 f) ≤
      ∑' m : ℕ, snorm T w (PowerSeries.coeff (m + 1) f) * snorm T w φ ^ (m + 1) := by
  classical
  calc
    snorm T w (vcomp f φ - PowerSeries.coeff 0 f) ≤
        ∑' m : ℕ, snorm T w
          (PowerSeries.coeff (m + 1) f * φ ^ (m + 1)) := by
      unfold snorm
      calc
        ∑' d : Fin n →₀ ℕ,
            {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
              (fun d => (‖MvPowerSeries.coeff d
                (vcomp f φ - PowerSeries.coeff 0 f)‖₊ : ℝ≥0∞) * expWeight w d) d
            ≤ ∑' d : Fin n →₀ ℕ, ∑' m : ℕ,
                {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
                  (fun d => (‖MvPowerSeries.coeff d
                    (PowerSeries.coeff (m + 1) f * φ ^ (m + 1))‖₊ : ℝ≥0∞) * expWeight w d) d := by
          refine ENNReal.tsum_le_tsum fun d => ?_
          by_cases hd : ⇑d ∈ T
          · have hd' : d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hd
            rw [Set.indicator_apply, if_pos hd']
            simp only [Set.indicator_apply, if_pos hd']
            calc
              (‖MvPowerSeries.coeff d
                  (vcomp f φ - PowerSeries.coeff 0 f)‖₊ : ℝ≥0∞) * expWeight w d
                  ≤ (∑' m : ℕ, (‖MvPowerSeries.coeff d
                    (PowerSeries.coeff (m + 1) f * φ ^ (m + 1))‖₊ : ℝ≥0∞)) * expWeight w d :=
                    by gcongr; exact coeff_vcomp_sub_nnnorm_le_tsum (f := f) (φ := φ) d
              _ = ∑' m : ℕ, (‖MvPowerSeries.coeff d
                    (PowerSeries.coeff (m + 1) f * φ ^ (m + 1))‖₊ : ℝ≥0∞) * expWeight w d :=
                    (ENNReal.tsum_mul_right).symm
          · simp [hd]
        _ = ∑' m : ℕ, ∑' d : Fin n →₀ ℕ,
              {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
                (fun d => (‖MvPowerSeries.coeff d
                  (PowerSeries.coeff (m + 1) f * φ ^ (m + 1))‖₊ : ℝ≥0∞) * expWeight w d) d :=
              ENNReal.tsum_comm
        _ = ∑' m : ℕ, snorm T w
              (PowerSeries.coeff (m + 1) f * φ ^ (m + 1)) := rfl
    _ ≤ ∑' m : ℕ,
          (snorm T w (PowerSeries.coeff (m + 1) f) *
            snorm T w φ ^ (m + 1)) := by
      refine ENNReal.tsum_le_tsum fun m => ?_
      calc
        snorm T w (PowerSeries.coeff (m + 1) f * φ ^ (m + 1))
            ≤ snorm T w (PowerSeries.coeff (m + 1) f) *
                snorm T w (φ ^ (m + 1)) := snorm_mul_le_clean hT w _ _
        _ ≤ snorm T w (PowerSeries.coeff (m + 1) f) * snorm T w φ ^ (m + 1) := by
          gcongr
          exact snorm_pow_le_clean hT w φ (m + 1)

end Hilbert16.MixedLayers
