import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormAdd
import Hilbert16.MixedLayers.Pending.SnormMulStrict
/-!
# Strict submultiplicativity of the joint norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem snorm_add_le_local (T : Set (Fin n → ℕ)) (w : ℝ≥0)
    (s t : FastSeries n) : snorm T w (s + t) ≤ snorm T w s + snorm T w t := by
  unfold snorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  by_cases hd : ⇑d ∈ T
  · simp [Set.indicator, hd]
    calc
      (‖MvPowerSeries.coeff d s + MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d
          ≤ ((‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) +
              (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞)) * expWeight w d := by
                gcongr
                exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
      _ = (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d +
          (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞) * expWeight w d := by rw [add_mul]
  · simp [Set.indicator, hd]

private theorem snorm_sum_le_local {α : Type*} (T : Set (Fin n → ℕ)) (w : ℝ≥0)
    (s : Finset α) (f : α → FastSeries n) :
    snorm T w (∑ a ∈ s, f a) ≤ ∑ a ∈ s, snorm T w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [snorm]
  | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using
        (snorm_add_le_local T w (f a) (∑ b ∈ s, f b)).trans
          (add_le_add_right ih (snorm T w (f a)))

/- Proof sketch. As `jnorm_mul_le` (Cauchy product over the state antidiagonal), with `snorm_mul_le_strict hT w (hf p) (g_l) D` for each pair instead of `snorm_mul_le`. -/
/-- If no state row of `f` has a fast constant term, the degree `≤ D + 1` part of `f * g` only sees the degree `≤ D` part of `g`. -/
theorem jnorm_mul_le_strict {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0)
    {f : StateSeries n} (hf : ∀ m, MvPowerSeries.coeff 0 (PowerSeries.coeff m f) = 0)
    (g : StateSeries n) (D : ℕ) :
    jnorm (degLE T (D + 1)) w r (f * g) ≤ jnorm (degLE T (D + 1)) w r f * jnorm (degLE T D) w r g := by
  classical
  let U := degLE T (D + 1)
  let V := degLE T D
  let a : ℕ → ℝ≥0∞ := fun p => snorm U w (PowerSeries.coeff p f) * (r : ℝ≥0∞) ^ p
  let b : ℕ → ℝ≥0∞ := fun q => snorm V w (PowerSeries.coeff q g) * (r : ℝ≥0∞) ^ q
  have hrow (m : ℕ) :
      snorm U w (PowerSeries.coeff m (f * g)) ≤
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          snorm U w (PowerSeries.coeff kl.1 f) * snorm V w (PowerSeries.coeff kl.2 g) := by
    rw [PowerSeries.coeff_mul]
    refine (snorm_sum_le_local U w (Finset.HasAntidiagonal.antidiagonal (A := ℕ) m)
      (fun kl => PowerSeries.coeff kl.1 f * PowerSeries.coeff kl.2 g)).trans ?_
    exact Finset.sum_le_sum fun kl hkl =>
      snorm_mul_le_strict hT w (hf kl.1) (PowerSeries.coeff kl.2 g) D
  have hterm (m : ℕ) :
      snorm U w (PowerSeries.coeff m (f * g)) * (r : ℝ≥0∞) ^ m ≤
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m, a kl.1 * b kl.2 := by
    calc
      snorm U w (PowerSeries.coeff m (f * g)) * (r : ℝ≥0∞) ^ m ≤
          (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
            snorm U w (PowerSeries.coeff kl.1 f) * snorm V w (PowerSeries.coeff kl.2 g)) *
              (r : ℝ≥0∞) ^ m := by gcongr; exact hrow m
      _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
            (snorm U w (PowerSeries.coeff kl.1 f) * snorm V w (PowerSeries.coeff kl.2 g)) *
              (r : ℝ≥0∞) ^ m := by rw [Finset.sum_mul]
      _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m, a kl.1 * b kl.2 := by
        apply Finset.sum_congr rfl
        intro kl hkl
        have hsum : kl.1 + kl.2 = m := by simpa using hkl
        dsimp [a, b]
        rw [← hsum, pow_add]
        ring
  calc
    jnorm U w r (f * g) ≤ ∑' m,
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m, a kl.1 * b kl.2 := by
      unfold jnorm
      exact ENNReal.tsum_le_tsum hterm
    _ = (∑' p, a p) * ∑' q, b q := by
      symm
      calc
        (∑' p, a p) * ∑' q, b q = ∑' x : ℕ × ℕ, a x.1 * b x.2 := by
          calc
            (∑' p, a p) * ∑' q, b q = ∑' p, a p * ∑' q, b q := by
              rw [← ENNReal.tsum_mul_right]
            _ = ∑' p, ∑' q, a p * b q := by
              congr 1
              ext p
              rw [← ENNReal.tsum_mul_left]
            _ = ∑' x : ℕ × ℕ, a x.1 * b x.2 := by
              rw [← ENNReal.tsum_prod]
        _ = ∑' m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
              a kl.1 * b kl.2 := by
          calc
            _ = ∑' x : Σ m : ℕ, Finset.HasAntidiagonal.antidiagonal m,
                  a x.2.1.1 * b x.2.1.2 := by
              symm
              exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq
                (fun z : ℕ × ℕ => a z.1 * b z.2)
            _ = _ := by
              conv_rhs =>
                congr
                ext m
                rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
              rw [← ENNReal.tsum_sigma]
              rfl
    _ = jnorm U w r f * jnorm V w r g := by
      simp [a, b, U, V, jnorm]

end Hilbert16.MixedLayers
