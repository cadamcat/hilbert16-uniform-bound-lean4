import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact rational fields and bounded degrees after pure state scaling -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def rescaledNumerator (N D : Polynomial ℝ) (s γ : ℝ) : Polynomial ℝ :=
  translatedPolynomial N 0 s -
    Polynomial.C (s * γ) * Polynomial.X * translatedPolynomial D 0 s

def rescaledDenominator (D : Polynomial ℝ) (s : ℝ) : Polynomial ℝ :=
  Polynomial.C s * translatedPolynomial D 0 s

theorem natDegree_rescaledNumerator_le (N D : Polynomial ℝ) (s γ : ℝ) :
    (rescaledNumerator N D s γ).natDegree ≤ max N.natDegree (D.natDegree + 1) := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le_max (natDegree_translatedPolynomial_le N 0 s)
  have hlin : (Polynomial.C (s * γ) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hlin (natDegree_translatedPolynomial_le D 0 s))).trans_eq (Nat.add_comm _ _)

theorem natDegree_rescaledDenominator_le (D : Polynomial ℝ) (s : ℝ) :
    (rescaledDenominator D s).natDegree ≤ D.natDegree :=
  (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_translatedPolynomial_le D 0 s)

/-- The exact Euler scale correction raises the denominator contribution
to the numerator degree by at most one.
Source: 09-subdivision.tex:271–289. -/
theorem rescaledRational_identity (N D : Polynomial ℝ) (s γ z : ℝ)
    (hs : s ≠ 0) (hD : D.eval (s * z) ≠ 0) :
    N.eval (s * z) / D.eval (s * z) / s - γ * z =
      (rescaledNumerator N D s γ).eval z / (rescaledDenominator D s).eval z := by
  simp only [rescaledNumerator, rescaledDenominator, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_translatedPolynomial, zero_add]
  field_simp

#print axioms natDegree_rescaledNumerator_le
#print axioms natDegree_rescaledDenominator_le
#print axioms rescaledRational_identity

end Hilbert16.ScalarSubdivision
