import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormCMul
import Hilbert16.MixedLayers.Pending.SnormOne
/-!
# The joint fiber norm of a constant
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `slice m (C a) = if m = 0 then C a else 0` (`ser_ext`, `cf_slice`, `cf_C` in FastJointRing.lean, `Fin.append` at zero; the append of `κ` and `m` is `0` iff `κ = 0 ∧ m = 0`). So `knorm = snorm T w (C a)` (`tsum_eq_single 0`, `snorm` of `0` is `0`), and `snorm T w (C a) = snorm T w (C a * 1) = ‖a‖₊ * snorm T w 1 ≤ ‖a‖₊` (`snorm_C_mul`, `snorm_one_le`). -/
/-- The joint fiber norm of a constant is at most its absolute value. -/
theorem knorm_C_le (T : Set (Fin n → ℕ)) (w r : ℝ≥0) (a : ℂ) :
    knorm T w r (MvPowerSeries.C a : FastSeries (n + 1)) ≤ ‖a‖₊ := by
  have hcfOne {k : ℕ} (μ : Fin k → ℕ) :
      cf (1 : FastSeries k) μ = if μ = 0 then 1 else 0 := by
    classical
    unfold cf
    rw [MvPowerSeries.coeff_one]
    by_cases h0 : μ = 0
    · subst μ
      have e : Finsupp.equivFunOnFinite.symm (0 : Fin k → ℕ) = 0 := by
        ext i
        simp
      simp [e]
    · rw [if_neg h0, if_neg]
      intro he
      apply h0
      funext i
      have hi := congrArg (fun d : Fin k →₀ ℕ => d i) he
      simpa using hi
  have hcfC {k : ℕ} (μ : Fin k → ℕ) :
      cf (MvPowerSeries.C a : FastSeries k) μ = if μ = 0 then a else 0 := by
    rw [← mul_one (MvPowerSeries.C a), cf_C_mul, hcfOne]
    split_ifs <;> simp
  have hcf0 {k : ℕ} (μ : Fin k → ℕ) : cf (0 : FastSeries k) μ = 0 := by
    simp [cf]
  have happend (κ : Fin n → ℕ) (m : ℕ) :
      Fin.append κ (fun _ : Fin 1 => m) = (0 : Fin (n + 1) → ℕ) ↔ κ = 0 ∧ m = 0 := by
    constructor
    · intro h
      constructor
      · funext i
        have hi := congrFun h (Fin.castAdd 1 i)
        simpa [Fin.append_left] using hi
      · have hi := congrFun h (Fin.last n)
        simpa [append_last] using hi
    · rintro ⟨rfl, rfl⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
  have hslice (m : ℕ) :
      slice m (MvPowerSeries.C a : FastSeries (n + 1)) =
        if m = 0 then MvPowerSeries.C a else 0 := by
    apply ser_ext
    intro κ
    rw [cf_slice]
    by_cases hm : m = 0
    · subst m
      simp [hcfC, happend]
    · simp [hm, hcfC, hcf0, happend]
  have hsnorm : snorm T w (MvPowerSeries.C a : FastSeries n) ≤ ‖a‖₊ := by
    unfold snorm expWeight
    calc
      _ ≤ ∑' d : Fin n →₀ ℕ, (if d = 0 then (‖a‖₊ : ℝ≥0∞) else 0) := by
        apply ENNReal.tsum_le_tsum
        intro d
        by_cases hdT : (d : Fin n → ℕ) ∈ T
        · by_cases hd : d = 0
          · subst d
            have hdT' : (0 : Fin n →₀ ℕ) ∈
                {e : Fin n →₀ ℕ | (e : Fin n → ℕ) ∈ T} := by
              simpa using hdT
            rw [Set.indicator_of_mem hdT']
            simp [MvPowerSeries.coeff_C, additiveFastDegree]
          · have hdT' : d ∈
                {e : Fin n →₀ ℕ | (e : Fin n → ℕ) ∈ T} := hdT
            rw [Set.indicator_of_mem hdT']
            simp [hd, MvPowerSeries.coeff_C]
        · have hdT' : d ∉
              {e : Fin n →₀ ℕ | (e : Fin n → ℕ) ∈ T} := hdT
          rw [Set.indicator_of_notMem hdT']
          simp
      _ = ‖a‖₊ := by
        rw [tsum_eq_single (0 : Fin n →₀ ℕ)]
        · simp
        · intro d hd
          simp [hd]
  calc
    knorm T w r (MvPowerSeries.C a : FastSeries (n + 1)) =
        snorm T w (MvPowerSeries.C a : FastSeries n) := by
      rw [knorm]
      simp_rw [hslice]
      rw [tsum_eq_single (0 : ℕ)]
      · simp
      · intro m hm
        simp [hm, snorm]
    _ ≤ ‖a‖₊ := hsnorm

end Hilbert16.MixedLayers
