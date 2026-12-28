import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Submultiplicativity on lower sets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. `MvPowerSeries.coeff_mul`: the coefficient at `d` is `∑_{(a,b) ∈ antidiagonal d} coeff a s * coeff b t`; `nnnorm_sum_le`, `nnnorm_mul`. If `⇑d ∈ T` then `⇑a, ⇑b ≤ ⇑d` lie in `T` (`hT`; `Finsupp.le_def`/`Finsupp.coe_le`... from `a + b = d`), and `expWeight w d = expWeight w a * expWeight w b` (`additiveFastDegree` is additive: `Finset.sum_add_distrib`, `pow_add`). So the `d`-term is at most `∑_{antidiagonal d} f a * g b` with `f`, `g` the indicator terms of `s`, `t`. Sum over `d` and use the Cauchy product formula in `ℝ≥0∞` (`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal`, every family is summable: `ENNReal.summable`). -/
/-- On a lower set of fast indices the norm is submultiplicative. -/
theorem snorm_mul_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0) (s t : FastSeries n) :
    snorm T w (s * t) ≤ snorm T w s * snorm T w t := by
  classical
  let f : (Fin n →₀ ℕ) → ℝ≥0∞ := fun a =>
    {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T}.indicator
      (fun a => (‖MvPowerSeries.coeff a s‖₊ : ℝ≥0∞) * expWeight w a) a
  let g : (Fin n →₀ ℕ) → ℝ≥0∞ := fun a =>
    {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T}.indicator
      (fun a => (‖MvPowerSeries.coeff a t‖₊ : ℝ≥0∞) * expWeight w a) a
  let q : (Fin n →₀ ℕ) → ℝ≥0∞ := fun d =>
    {d : Fin n →₀ ℕ | (d : Fin n → ℕ) ∈ T}.indicator
      (fun d => (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d) d
  change (∑' d, q d) ≤ (∑' a, f a) * ∑' b, g b
  have hterm (d : Fin n →₀ ℕ) :
      q d ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2 := by
    by_cases hd : (d : Fin n → ℕ) ∈ T
    · have hcoeffNN :
          ‖MvPowerSeries.coeff d (s * t)‖₊ ≤
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              ‖MvPowerSeries.coeff p.1 s‖₊ * ‖MvPowerSeries.coeff p.2 t‖₊ := by
        rw [MvPowerSeries.coeff_mul]
        calc
          ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
                MvPowerSeries.coeff p.1 s * MvPowerSeries.coeff p.2 t‖₊ ≤
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
                ‖MvPowerSeries.coeff p.1 s * MvPowerSeries.coeff p.2 t‖₊ :=
            nnnorm_sum_le _ _
          _ = _ := by simp [nnnorm_mul]
      have hcoeff :
          (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) ≤
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
                (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞) := by
        calc
          _ ≤ ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
                ‖MvPowerSeries.coeff p.1 s‖₊ * ‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr hcoeffNN
          _ = _ := by simp
      have hd' : d ∈ {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T} := hd
      have hq : q d =
          (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d := by
        change {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T}.indicator
          (fun a => (‖MvPowerSeries.coeff a (s * t)‖₊ : ℝ≥0∞) * expWeight w a) d = _
        rw [Set.indicator_of_mem hd']
      rw [hq]
      calc
        (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d ≤
            (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
                (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
                  (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞)) * expWeight w d :=
          mul_le_mul_of_nonneg_right hcoeff (zero_le : 0 ≤ expWeight w d)
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              f p.1 * g p.2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p hp
          have hsum : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp₁_le : (p.1 : Fin n → ℕ) ≤ (d : Fin n → ℕ) := by
            intro i
            have hi : p.1 i + p.2 i = d i := by
              simpa only [Finsupp.add_apply] using congrArg (fun z : Fin n →₀ ℕ => z i) hsum
            rw [← hi]
            exact Nat.le_add_right _ _
          have hp₂_le : (p.2 : Fin n → ℕ) ≤ (d : Fin n → ℕ) := by
            intro i
            have hi : p.1 i + p.2 i = d i := by
              simpa only [Finsupp.add_apply] using congrArg (fun z : Fin n →₀ ℕ => z i) hsum
            rw [← hi]
            exact Nat.le_add_left _ _
          have hp₁_mem : (p.1 : Fin n → ℕ) ∈ T := hT hp₁_le hd
          have hp₂_mem : (p.2 : Fin n → ℕ) ∈ T := hT hp₂_le hd
          have hp₁_ind : p.1 ∈ {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T} := hp₁_mem
          have hp₂_ind : p.2 ∈ {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T} := hp₂_mem
          have hdegree : additiveFastDegree (d : Fin n → ℕ) =
              additiveFastDegree (p.1 : Fin n → ℕ) +
                additiveFastDegree (p.2 : Fin n → ℕ) := by
            rw [← hsum]
            simp [additiveFastDegree, Finset.sum_add_distrib]
          have hweight : expWeight w d = expWeight w p.1 * expWeight w p.2 := by
            simp [expWeight, hdegree, pow_add]
          rw [hweight]
          have hf : f p.1 =
              (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) * expWeight w p.1 := by
            change {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T}.indicator
              (fun a => (‖MvPowerSeries.coeff a s‖₊ : ℝ≥0∞) * expWeight w a) p.1 = _
            rw [Set.indicator_of_mem hp₁_ind]
          have hg : g p.2 =
              (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞) * expWeight w p.2 := by
            change {a : Fin n →₀ ℕ | (a : Fin n → ℕ) ∈ T}.indicator
              (fun a => (‖MvPowerSeries.coeff a t‖₊ : ℝ≥0∞) * expWeight w a) p.2 = _
            rw [Set.indicator_of_mem hp₂_ind]
          rw [hf, hg]
          ac_rfl
    · simp [q, hd]
  have hanti :
      (∑' d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2) =
        (∑' a, f a) * ∑' b, g b := by
    calc
      (∑' d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2) =
          ∑' x : Σ d, Finset.HasAntidiagonal.antidiagonal d, f x.2.1.1 * g x.2.1.2 := by
        conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
        exact (ENNReal.tsum_sigma' (fun x : Σ d, Finset.HasAntidiagonal.antidiagonal d =>
          f x.2.1.1 * g x.2.1.2)).symm
      _ = ∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ), f p.1 * g p.2 := by
        exact Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => f p.1 * g p.2)
      _ = (∑' a, f a) * ∑' b, g b := by
        change (∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
          (fun a b => f a * g b) p.1 p.2) = _
        calc
          (∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
              (fun a b => f a * g b) p.1 p.2) = ∑' a, ∑' b, f a * g b :=
            ENNReal.tsum_prod (f := fun a b => f a * g b)
          _ = ∑' a, f a * ∑' b, g b := by
            congr 1
            funext a
            exact ENNReal.tsum_mul_left
          _ = (∑' a, f a) * ∑' b, g b := ENNReal.tsum_mul_right
  calc
    (∑' d, q d) ≤ ∑' d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2 :=
      ENNReal.summable.tsum_le_tsum hterm ENNReal.summable
    _ = (∑' a, f a) * ∑' b, g b := hanti

end Hilbert16.MixedLayers
