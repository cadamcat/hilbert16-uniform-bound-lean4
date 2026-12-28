import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetMonomialShape
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.RecipeShape
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Quantitative bounds for physical clock monomials -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem inverse_power_bound {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    {q d m : ℕ} (hqd : q ≤ d) (hd : d ≤ q + m) :
    t ^ d ≤ max 1 r ^ m * r ^ q := by
  have hr : 0 ≤ r := ht.trans htr
  have he : d = q + (d - q) := by omega
  have hm : d - q ≤ m := by omega
  calc t ^ d ≤ r ^ d := pow_le_pow_left₀ ht htr d
    _ = r ^ q * r ^ (d - q) := by conv_lhs => rw [he, pow_add]
    _ ≤ r ^ q * max 1 r ^ m := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hr (le_max_right 1 r) _).trans
        (pow_le_pow_right₀ (le_max_left 1 r) hm)) (pow_nonneg hr q)
    _ = _ := by ring

theorem physicalTerm_bound {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) (B E Rb r : ℝ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hRb : 1 ≤ Rb)
    (hc : ‖R.coefficient p z.2 z.1.1 z.1.2‖ ≤ B)
    (he : ‖Complex.exp (-((R.monomial p).rate 0 : ℂ) * z.1.1) *
      Complex.exp (-((R.monomial p).rate 1 : ℂ) * z.1.2)‖ ≤ E)
    (hL : ‖z.1.1‖ ≤ Rb) (hi : ‖z.1.1⁻¹‖ ≤ r)
    (A q m : ℕ) (ha : (R.monomial p).clockPower 0 ≤ A)
    (hq : q ≤ (R.monomial p).inversePower 0)
    (hd : (R.monomial p).inversePower 0 ≤ q + m) :
    ‖physicalTerm R p z‖ ≤ B * E * Rb ^ A * (max 1 r ^ m * r ^ q) := by
  have hpow : ‖z.1.1‖ ^ (R.monomial p).clockPower 0 ≤ Rb ^ A :=
    (pow_le_pow_left₀ (norm_nonneg _) hL _).trans (pow_le_pow_right₀ hRb ha)
  have hinv := inverse_power_bound (norm_nonneg _) hi hq hd
  have hRb0 : 0 ≤ Rb := by linarith
  unfold physicalTerm
  rw [mul_assoc (R.coefficient p z.2 z.1.1 z.1.2), norm_mul, norm_mul, norm_mul,
    norm_pow, norm_pow]
  exact mul_le_mul (mul_le_mul (mul_le_mul hc he (norm_nonneg _) hB) hpow
    (by positivity) (mul_nonneg hB hE)) hinv (by positivity) (by positivity)

/-- Both the tree exponentials and the free exponential fit a single bound on bounded clocks. -/
theorem base_monomial_exp_bound {S : MixedSpec} (c₀ ν : ℝ) (i : MixedComparableIndex S c₀)
    (L W : ℂ) {Rb : ℝ} (hRb : 0 ≤ Rb) (hL : ‖L‖ ≤ Rb) (hW : ‖W‖ ≤ Rb)
    (hcharge : (mixedComparableMonomial c₀ i).rate 0 + c₀ * (mixedComparableMonomial c₀ i).rate 1 = ν) :
    ‖Complex.exp (-((mixedComparableMonomial c₀ i).rate 0 : ℂ) * L) *
      Complex.exp (-((mixedComparableMonomial c₀ i).rate 1 : ℂ) * W)‖ ≤
      Real.exp ((|ν| + 1) * Rb) := by
  have hν0 := abs_nonneg ν
  cases i with
  | none =>
    cases hd : S.damped with
    | false => simp [mixedComparableMonomial, hd]; positivity
    | true =>
      simp only [mixedComparableMonomial, hd, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
        Complex.ofReal_one, neg_mul]
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      simp only [one_mul, norm_neg]
      nlinarith
  | some i =>
    rcases i with ⟨t,a,q⟩
    have ht : (t : ℝ) = ν := by simpa [mixedComparableMonomial] using hcharge
    simp only [mixedComparableMonomial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, ht]
    nlinarith [mul_le_mul_of_nonneg_left hL hν0]

end Hilbert16.MixedLayers.MixedChargeExpansion
