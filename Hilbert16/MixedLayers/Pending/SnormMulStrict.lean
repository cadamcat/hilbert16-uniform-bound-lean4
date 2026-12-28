import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
/-!
# Strict submultiplicativity
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

/- Proof sketch. As `snorm_mul_le` (`MvPowerSeries.coeff_mul`, Cauchy product in `ℝ≥0∞`). In the antidiagonal of `d` with `⇑d ∈ degLE T (D + 1)`, a pair `(a, b)` with `a = 0` contributes `coeff 0 s * _ = 0` (`hs`); otherwise `additiveFastDegree ⇑a ≥ 1`, so `additiveFastDegree ⇑b ≤ D`, and `⇑a ≤ ⇑d`, `⇑b ≤ ⇑d` are in `T` (`hT`). Hence the `d`-term is at most `∑_{antidiagonal d} f a * g b` with `f` the indicator term of `s` on `degLE T (D + 1)` and `g` that of `t` on `degLE T D`. -/
/-- If `s` has no constant term, the coefficients of `s * t` of degree at most `D + 1` only see the coefficients of `t` of degree at most `D`. -/
theorem snorm_mul_le_strict {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0) {s : FastSeries n}
    (hs : MvPowerSeries.coeff 0 s = 0) (t : FastSeries n) (D : ℕ) :
    snorm (degLE T (D + 1)) w (s * t) ≤ snorm (degLE T (D + 1)) w s * snorm (degLE T D) w t := by
  classical
  let f : (Fin n →₀ ℕ) → ℝ≥0∞ :=
    {a : Fin n →₀ ℕ | ⇑a ∈ degLE T (D + 1)}.indicator
      (fun a => (‖MvPowerSeries.coeff a s‖₊ : ℝ≥0∞) * expWeight w a)
  let g : (Fin n →₀ ℕ) → ℝ≥0∞ :=
    {a : Fin n →₀ ℕ | ⇑a ∈ degLE T D}.indicator
      (fun a => (‖MvPowerSeries.coeff a t‖₊ : ℝ≥0∞) * expWeight w a)
  have hcoeff (d : Fin n →₀ ℕ) :
      (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
            (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞) := by
    rw [MvPowerSeries.coeff_mul]
    have hnn :
        ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            MvPowerSeries.coeff p.1 s * MvPowerSeries.coeff p.2 t‖₊ ≤
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            ‖MvPowerSeries.coeff p.1 s‖₊ * ‖MvPowerSeries.coeff p.2 t‖₊ := by
      calc
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            ‖MvPowerSeries.coeff p.1 s * MvPowerSeries.coeff p.2 t‖₊ := nnnorm_sum_le _ _
        _ = _ := by simp [nnnorm_mul]
    exact_mod_cast hnn
  have hpoint (d : Fin n →₀ ℕ) :
      {d : Fin n →₀ ℕ | ⇑d ∈ degLE T (D + 1)}.indicator
          (fun d => (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d) d ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2 := by
    by_cases hd : ⇑d ∈ degLE T (D + 1)
    · have hdm : d ∈ {x : Fin n →₀ ℕ | ⇑x ∈ degLE T (D + 1)} := hd
      rw [Set.indicator_of_mem hdm]
      have hterms (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ))
          (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) :
          ((‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
              (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞)) * expWeight w d =
            f p.1 * g p.2 := by
        rcases p with ⟨a, b⟩
        have hab : a + b = d := by simpa using hp
        by_cases ha : a = 0
        · subst a
          simp [f, g, hs]
        · have hdegree :
              additiveFastDegree ⇑a + additiveFastDegree ⇑b = additiveFastDegree ⇑d := by
            unfold additiveFastDegree
            rw [← hab]
            simp [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          have hdegreeA : 1 ≤ additiveFastDegree ⇑a := by
            obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha
            unfold additiveFastDegree
            exact le_trans (Nat.one_le_iff_ne_zero.mpr hi)
              (Finset.single_le_sum (fun j hj => Nat.zero_le _) (Finset.mem_univ i))
          have hdegreeB : additiveFastDegree ⇑b ≤ D := by
            have hdegreeBplus : additiveFastDegree ⇑b + 1 ≤ D + 1 := by
              calc
                additiveFastDegree ⇑b + 1 ≤ additiveFastDegree ⇑a + additiveFastDegree ⇑b := by
                  omega
                _ = additiveFastDegree ⇑d := hdegree
                _ ≤ D + 1 := hd.2
            omega
          have hleA : a ≤ d := by
            rw [← hab]
            exact le_add_of_nonneg_right (show 0 ≤ b from bot_le)
          have hleB : b ≤ d := by
            rw [← hab]
            exact le_add_of_nonneg_left (show 0 ≤ a from bot_le)
          have hleAfun : ⇑a ≤ ⇑d := by
            intro i
            exact (Finsupp.le_def.mp hleA) i
          have hleBfun : ⇑b ≤ ⇑d := by
            intro i
            exact (Finsupp.le_def.mp hleB) i
          have haT : ⇑a ∈ T := hT hleAfun hd.1
          have hbT : ⇑b ∈ T := hT hleBfun hd.1
          have hdegreeA_le : additiveFastDegree ⇑a ≤ additiveFastDegree ⇑d :=
            Finset.sum_le_sum fun i _ => hleAfun i
          have haJ : ⇑a ∈ degLE T (D + 1) :=
            ⟨haT, hdegreeA_le.trans hd.2⟩
          have hbK : ⇑b ∈ degLE T D := ⟨hbT, hdegreeB⟩
          have hweight : expWeight w d = expWeight w a * expWeight w b := by
            unfold expWeight
            rw [← hdegree, pow_add]
          simp [f, g, haJ, hbK, hweight, mul_assoc, mul_left_comm, mul_comm]
      calc
        _ ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              (‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
                (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞)) * expWeight w d :=
              mul_le_mul_of_nonneg_right (hcoeff d) bot_le
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              ((‖MvPowerSeries.coeff p.1 s‖₊ : ℝ≥0∞) *
                (‖MvPowerSeries.coeff p.2 t‖₊ : ℝ≥0∞)) * expWeight w d := by
              rw [Finset.sum_mul]
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2 := by
              apply Finset.sum_congr rfl
              intro p hp
              exact hterms p hp
    · have hdm : d ∉ {x : Fin n →₀ ℕ | ⇑x ∈ degLE T (D + 1)} := hd
      rw [Set.indicator_of_notMem hdm]
      exact bot_le
  have hprod : (∑' a, f a) * ∑' b, g b = ∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
      f p.1 * g p.2 := by
    rw [← ENNReal.tsum_mul_right]
    calc
      (∑' a, f a * ∑' b, g b) = ∑' a, ∑' b, f a * g b := by
        congr 1
        funext a
        symm
        exact ENNReal.tsum_mul_left
      _ = ∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ), f p.1 * g p.2 := by
        symm
        simpa using (ENNReal.tsum_prod (f := fun a b => f a * g b))
  have hanti :
      (∑' d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2) =
        ∑' p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ), f p.1 * g p.2 := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
      (fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => f p.1 * g p.2)]
    conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    rw [← ENNReal.tsum_sigma]
    simp [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd]
  have hglobal :
      (∑' d, {d : Fin n →₀ ℕ | ⇑d ∈ degLE T (D + 1)}.indicator
        (fun d => (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d) d) ≤
        (∑' a, f a) * ∑' b, g b := calc
    (∑' d, {d : Fin n →₀ ℕ | ⇑d ∈ degLE T (D + 1)}.indicator
      (fun d => (‖MvPowerSeries.coeff d (s * t)‖₊ : ℝ≥0∞) * expWeight w d) d) ≤
        ∑' d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p.1 * g p.2 :=
      ENNReal.tsum_le_tsum hpoint
    _ = (∑' a, f a) * ∑' b, g b := by rw [hanti, hprod]
  simpa [snorm, f, g] using hglobal

end Hilbert16.MixedLayers
