import Mathlib.Algebra.Polynomial.Derivative
import Hilbert16.Blueprint.Subdivision.ScalarForms
/-! # Polynomial numerators for successive rational derivatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def rationalJetNumerator (P Q : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => P
  | k + 1 => (rationalJetNumerator P Q k).derivative * Q -
      Polynomial.C (k + 1 : ℂ) * rationalJetNumerator P Q k * Q.derivative

/-- Differentiating the quotient successively raises its denominator
power while its numerator remains a polynomial in the original
coefficients. Source: 09-subdivision.tex:331–340. -/
def RationalJetFormulaStatement : Prop :=
  ∀ (P Q : Polynomial ℂ) (k : ℕ) (z : ℂ), Q.eval z ≠ 0 →
    iteratedDeriv k (fun w => P.eval w / Q.eval w) z =
      (rationalJetNumerator P Q k).eval z / Q.eval z ^ (k + 1)

end Hilbert16.ScalarSubdivision
