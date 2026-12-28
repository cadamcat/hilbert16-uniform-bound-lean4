import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.NormalizedInnerCoefficients
import Hilbert16.ScalarSubdivision.RationalJetContinuity
import Hilbert16.ScalarSubdivision.ScaledTaylorRemainders
/-! # Exact inner normalization of a Taylor polynomial and its full error -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem innerMonicPolynomial_eval {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℂ) :
    (innerMonicPolynomial c).eval z = z ^ (n + 1) + ∑ j, (c j : ℂ) * z ^ j.val := by
  simp [innerMonicPolynomial, finiteComplexCoefficientPolynomial, finiteCoefficientPolynomial,
    Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem inner_taylor_polynomial_scaling {n : ℕ} (c : ℕ → ℝ) {s : ℝ}
    (hs : s ≠ 0) (hleading : c (n + 1) ≠ 0) (z : ℂ) :
    (∑ k ∈ Finset.range (n + 2), (c k : ℂ) * ((s : ℂ) * z) ^ k) =
      (c (n + 1) : ℂ) * (s : ℂ) ^ (n + 1) *
        (innerMonicPolynomial
          (normalizedLowerCoefficients (c (n + 1)) (fun j : Fin (n + 1) => c j.val) s)).eval z := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hlc : (c (n + 1) : ℂ) ≠ 0 := by exact_mod_cast hleading
  have hterm (j : Fin (n + 1)) :
      (c (n + 1) : ℂ) * (s : ℂ) ^ (n + 1) *
          (normalizedLowerCoefficients (c (n + 1)) (fun j : Fin (n + 1) => c j.val) s j : ℂ) =
        (c j.val : ℂ) * (s : ℂ) ^ j.val := by
    have hpow : (s : ℂ) ^ (n + 1) =
        (s : ℂ) ^ (n + 1 - j.val) * (s : ℂ) ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt j.isLt)]
    rw [hpow, normalizedLowerCoefficients]
    push_cast
    field_simp
  rw [Finset.sum_range_succ, innerMonicPolynomial_eval]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (c k : ℂ) * ((s : ℂ) * z) ^ k)]
  rw [mul_add, Finset.mul_sum]
  simp only [mul_pow]
  have hsum : (∑ j : Fin (n + 1), (c j.val : ℂ) * ((s : ℂ) ^ j.val * z ^ j.val)) =
      ∑ j : Fin (n + 1), (c (n + 1) : ℂ) * (s : ℂ) ^ (n + 1) *
        ((normalizedLowerCoefficients (c (n + 1)) (fun j : Fin (n + 1) => c j.val) s j : ℂ) * z ^ j.val) := by
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ((c j.val : ℂ) * (s : ℂ) ^ j.val) * z ^ j.val := by ring
      _ = ((c (n + 1) : ℂ) * (s : ℂ) ^ (n + 1) *
          (normalizedLowerCoefficients (c (n + 1)) (fun j : Fin (n + 1) => c j.val) s j : ℂ)) *
            z ^ j.val := (congrArg (fun w : ℂ => w * z ^ j.val) (hterm j)).symm
      _ = _ := by ring
  rw [hsum]
  ring

/-- The exact scaled field keeps both the Euler multiplier and the full
linear logarithmic drift. Source: 09-subdivision.tex:479–493. -/
theorem inner_taylor_field_identity {n : ℕ} (c : ℕ → ℝ) (H F : ℂ → ℂ)
    {s : ℝ} (hs : s ≠ 0) (hleading : c (n + 1) ≠ 0) (h γ : ℝ)
    (hF : ∀ r, F r = (∑ k ∈ Finset.range (n + 2), (c k : ℂ) * r ^ k) +
      (c (n + 1) : ℂ) * r ^ (n + 2) * H r) (z : ℂ) :
    (h : ℂ) * F ((s : ℂ) * z) / (s : ℂ) - (γ : ℂ) * z =
      (h * c (n + 1) * s ^ n : ℝ) *
        ((innerMonicPolynomial
          (normalizedLowerCoefficients (c (n + 1)) (fun j : Fin (n + 1) => c j.val) s)).eval z +
            scaledTaylorRemainder H (n + 2) s z) - (γ : ℂ) * z := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [hF, inner_taylor_polynomial_scaling c hs hleading z, scaledTaylorRemainder]
  push_cast
  simp only [mul_pow, pow_succ]
  field_simp
  <;> ring

#print axioms innerMonicPolynomial_eval
#print axioms inner_taylor_polynomial_scaling
#print axioms inner_taylor_field_identity

end Hilbert16.ScalarSubdivision
