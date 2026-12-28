import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormAdd
import Hilbert16.MixedLayers.Pending.SnormMul
/-!
# Submultiplicativity of the joint norm
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem snorm_add_le_aux (T : Set (Fin n → ℕ)) (w : ℝ≥0)
    (s t : FastSeries n) : snorm T w (s + t) ≤ snorm T w s + snorm T w t := by
  classical
  unfold snorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro d
  by_cases hd : (⇑d : Fin n → ℕ) ∈ T
  · have hd' : d ∈ {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T} := hd
    rw [Set.indicator_of_mem hd', Set.indicator_of_mem hd', Set.indicator_of_mem hd']
    simp only [map_add]
    have hnorm := nnnorm_add_le (MvPowerSeries.coeff d s) (MvPowerSeries.coeff d t)
    calc
      _ ≤ ((‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) +
          (‖MvPowerSeries.coeff d t‖₊ : ℝ≥0∞)) * expWeight w d :=
        mul_le_mul_left (by exact_mod_cast hnorm) _
      _ = _ := by rw [add_mul]
  · have hd' : d ∉ {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T} := hd
    simp [hd']

private theorem snorm_finset_sum_le {α : Type*} [DecidableEq α]
    (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s : Finset α) (u : α → FastSeries n) :
    snorm T w (∑ i ∈ s, u i) ≤ ∑ i ∈ s, snorm T w (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [snorm]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (snorm_add_le_aux T w (u a) (∑ i ∈ s, u i)).trans (by
        simpa [add_comm] using add_le_add_right ih (snorm T w (u a)))

private theorem tsum_mul_tsum_antidiagonal {α : Type*} [AddCommMonoid α]
    [Finset.HasAntidiagonal α] (f g : α → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) =
      ∑' d, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, f ab.1 * g ab.2 := by
  classical
  calc
    _ = ∑' a, f a * (∑' b, g b) := by rw [← ENNReal.tsum_mul_right]
    _ = ∑' a, ∑' b, f a * g b := by simp_rw [← ENNReal.tsum_mul_left]
    _ = ∑' ab : α × α, f ab.1 * g ab.2 := by
      simpa using (ENNReal.tsum_prod' (f := fun ab : α × α => f ab.1 * g ab.2)).symm
    _ = ∑' d, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, f ab.1 * g ab.2 := by
      rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
        (fun ab : α × α => f ab.1 * g ab.2)]
      change (∑' ab : Σ d : α, ↥(Finset.HasAntidiagonal.antidiagonal d),
        f ab.2.val.1 * g ab.2.val.2) = _
      calc
        _ = ∑' d, ∑' ab : ↥(Finset.HasAntidiagonal.antidiagonal d),
            f ab.val.1 * g ab.val.2 := by
          simpa using (ENNReal.tsum_sigma
            (f := fun (d : α) (ab : ↥(Finset.HasAntidiagonal.antidiagonal d)) =>
              f ab.val.1 * g ab.val.2))
        _ = _ := by
          apply tsum_congr
          intro d
          calc
            _ = ∑ ab : ↥(Finset.HasAntidiagonal.antidiagonal d),
                f ab.val.1 * g ab.val.2 := by
              exact tsum_fintype (β := ↥(Finset.HasAntidiagonal.antidiagonal d))
                (L := .unconditional _)
                (fun ab => f ab.val.1 * g ab.val.2)
            _ = _ := by
              exact Finset.sum_finset_coe (fun ab : α × α => f ab.1 * g ab.2)
                (Finset.HasAntidiagonal.antidiagonal d)

private theorem snorm_mul_le_aux {T : Set (Fin n → ℕ)} (hT : IsLowerSet T)
    (w : ℝ≥0) (s t : FastSeries n) : snorm T w (s * t) ≤ snorm T w s * snorm T w t := by
  classical
  let a : (Fin n →₀ ℕ) → ℝ≥0∞ := fun d =>
    {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T}.indicator
      (fun e => (‖MvPowerSeries.coeff e s‖₊ : ℝ≥0∞) * expWeight w e) d
  let b : (Fin n →₀ ℕ) → ℝ≥0∞ := fun d =>
    {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T}.indicator
      (fun e => (‖MvPowerSeries.coeff e t‖₊ : ℝ≥0∞) * expWeight w e) d
  have hrow (d : Fin n →₀ ℕ) :
      {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T}.indicator
        (fun e => (‖MvPowerSeries.coeff e (s * t)‖₊ : ℝ≥0∞) * expWeight w e) d ≤
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, a ab.1 * b ab.2 := by
    by_cases hd : (⇑d : Fin n → ℕ) ∈ T
    · have hd' : d ∈ {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T} := hd
      rw [Set.indicator_of_mem hd']
      have hnorm : ‖MvPowerSeries.coeff d (s * t)‖₊ ≤
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
            ‖MvPowerSeries.coeff ab.1 s * MvPowerSeries.coeff ab.2 t‖₊ := by
        rw [MvPowerSeries.coeff_mul]
        exact nnnorm_sum_le _ _
      calc
        _ ≤ ((∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
            ‖MvPowerSeries.coeff ab.1 s * MvPowerSeries.coeff ab.2 t‖₊ : ℝ≥0) : ℝ≥0∞) *
              expWeight w d := by
            exact mul_le_mul_left (by exact_mod_cast hnorm) _
        _ = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
            (‖MvPowerSeries.coeff ab.1 s * MvPowerSeries.coeff ab.2 t‖₊ : ℝ≥0∞) *
              expWeight w d := by
            rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
        _ ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, a ab.1 * b ab.2 := by
          apply Finset.sum_le_sum
          intro ab hab
          have hab' : ab.1 + ab.2 = d :=
            (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := ab)).mp hab
          have hle₁ : (⇑ab.1 : Fin n → ℕ) ≤ ⇑d := by
            intro i
            calc
              ab.1 i ≤ ab.1 i + ab.2 i := Nat.le_add_right _ _
              _ = d i := by
                simpa using congrArg (fun e : Fin n →₀ ℕ => e i) hab'
          have hle₂ : (⇑ab.2 : Fin n → ℕ) ≤ ⇑d := by
            intro i
            calc
              ab.2 i ≤ ab.1 i + ab.2 i := Nat.le_add_left _ _
              _ = d i := by
                simpa using congrArg (fun e : Fin n →₀ ℕ => e i) hab'
          have hT₁ : (⇑ab.1 : Fin n → ℕ) ∈ T := hT hle₁ hd
          have hT₂ : (⇑ab.2 : Fin n → ℕ) ∈ T := hT hle₂ hd
          have hdegree : additiveFastDegree (⇑d) =
              additiveFastDegree (⇑ab.1) + additiveFastDegree (⇑ab.2) := by
            rw [← hab']
            simp [additiveFastDegree, Finset.sum_add_distrib]
          have hweight : expWeight w d = expWeight w ab.1 * expWeight w ab.2 := by
            simp [expWeight, hdegree, pow_add]
          have heq :
              (‖MvPowerSeries.coeff ab.1 s * MvPowerSeries.coeff ab.2 t‖₊ : ℝ≥0∞) *
                  expWeight w d = a ab.1 * b ab.2 := by
            rw [hweight, nnnorm_mul]
            simp [a, b, hT₁, hT₂]; ac_rfl
          exact heq.le
    · have hd' : d ∉ {e : Fin n →₀ ℕ | (⇑e : Fin n → ℕ) ∈ T} := hd
      simp [hd']
  unfold snorm
  calc
    _ ≤ ∑' d, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, a ab.1 * b ab.2 :=
      ENNReal.tsum_le_tsum hrow
    _ = _ := (tsum_mul_tsum_antidiagonal a b).symm

/- Proof sketch. `PowerSeries.coeff_mul`: the state row `m` of `f * g` is `∑_{(p,l) ∈ antidiagonal m} f_p * g_l`. A finite sum is bounded termwise (`Finset.induction` with `snorm_add_le`), each term by `snorm_mul_le hT`. Then `r ^ m = r ^ p * r ^ l` on the antidiagonal and the Cauchy product in `ℝ≥0∞`: `∑' m, ∑_{antidiagonal m} a p * b l = (∑' p, a p) * (∑' l, b l)` (`ENNReal.tsum_mul_tsum`, `tsum_mul_tsum_eq_tsum_sum_antidiagonal` with `ENNReal.summable`). -/
/-- On a lower set of fast indices the joint norm is submultiplicative. -/
theorem jnorm_mul_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0) (f g : StateSeries n) :
    jnorm T w r (f * g) ≤ jnorm T w r f * jnorm T w r g := by
  classical
  let a : ℕ → ℝ≥0∞ := fun p => snorm T w (PowerSeries.coeff p f) * (r : ℝ≥0∞) ^ p
  let b : ℕ → ℝ≥0∞ := fun q => snorm T w (PowerSeries.coeff q g) * (r : ℝ≥0∞) ^ q
  let c : ℕ → ℝ≥0∞ := fun m => snorm T w (PowerSeries.coeff m (f * g)) * (r : ℝ≥0∞) ^ m
  have hrow (m : ℕ) : c m ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
      a kl.1 * b kl.2 := by
    change snorm T w (PowerSeries.coeff m (f * g)) * (r : ℝ≥0∞) ^ m ≤ _
    rw [PowerSeries.coeff_mul]
    have hsum := snorm_finset_sum_le T w (Finset.HasAntidiagonal.antidiagonal (A := ℕ) m)
      (fun kl : ℕ × ℕ => PowerSeries.coeff kl.1 f * PowerSeries.coeff kl.2 g)
    calc
      _ ≤ (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          snorm T w (PowerSeries.coeff kl.1 f * PowerSeries.coeff kl.2 g)) *
            (r : ℝ≥0∞) ^ m := mul_le_mul_left hsum _
      _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          snorm T w (PowerSeries.coeff kl.1 f * PowerSeries.coeff kl.2 g) *
            (r : ℝ≥0∞) ^ m := by rw [Finset.sum_mul]
      _ ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          a kl.1 * b kl.2 := by
        apply Finset.sum_le_sum
        intro kl hkl
        have hkl' : kl.1 + kl.2 = m :=
          (Finset.HasAntidiagonal.mem_antidiagonal (n := m) (a := kl)).mp hkl
        have hmul := snorm_mul_le_aux hT w (PowerSeries.coeff kl.1 f) (PowerSeries.coeff kl.2 g)
        calc
          _ ≤ (snorm T w (PowerSeries.coeff kl.1 f) *
                snorm T w (PowerSeries.coeff kl.2 g)) * (r : ℝ≥0∞) ^ m :=
              mul_le_mul_left hmul _
          _ = a kl.1 * b kl.2 := by
            dsimp [a, b]
            rw [← hkl', pow_add]
            ac_rfl
  have hcauchy : (∑' p, a p) * (∑' q, b q) =
      ∑' m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
        a kl.1 * b kl.2 := by
    calc
      _ = ∑' p, a p * (∑' q, b q) := by rw [← ENNReal.tsum_mul_right]
      _ = ∑' p, ∑' q, a p * b q := by simp_rw [← ENNReal.tsum_mul_left]
      _ = ∑' kl : ℕ × ℕ, a kl.1 * b kl.2 := by
        simpa using
          (ENNReal.tsum_prod' (f := fun kl : ℕ × ℕ => a kl.1 * b kl.2)).symm
      _ = ∑' m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
            a kl.1 * b kl.2 := by
          rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
            (fun kl : ℕ × ℕ => a kl.1 * b kl.2)]
          change (∑' kl : Σ m : ℕ,
              ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m),
              a kl.2.val.1 * b kl.2.val.2) = _
          calc
            _ = ∑' m, ∑' kl :
                ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m),
                a kl.val.1 * b kl.val.2 := by
              simpa using (ENNReal.tsum_sigma
                (f := fun (m : ℕ)
                  (kl : ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m)) =>
                    a kl.val.1 * b kl.val.2))
            _ = _ := by
              apply tsum_congr
              intro m
              calc
                _ = ∑ kl :
                    ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m),
                    a kl.val.1 * b kl.val.2 := by
                  exact tsum_fintype (β :=
                    ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m))
                    (L := .unconditional _)
                    (fun kl => a kl.val.1 * b kl.val.2)
                _ = _ := by
                  exact Finset.sum_finset_coe
                    (fun kl : ℕ × ℕ => a kl.1 * b kl.2)
                    (Finset.HasAntidiagonal.antidiagonal (A := ℕ) m)
  change (∑' m, c m) ≤ (∑' p, a p) * (∑' q, b q)
  calc
    _ ≤ ∑' m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          a kl.1 * b kl.2 :=
      ENNReal.tsum_le_tsum hrow
    _ = _ := hcauchy.symm

end Hilbert16.MixedLayers
