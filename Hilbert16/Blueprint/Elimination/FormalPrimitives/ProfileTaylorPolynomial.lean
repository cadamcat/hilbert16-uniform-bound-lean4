import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `profileTaylorPolynomial`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- Extract a profile Taylor coefficient while retaining the complete finite
logarithm polynomial. The degree cutoff is the subword length. -/
def profileTaylorPolynomial {s p : ℕ} (bound : ℕ) (μ : Fin s → ℕ)
    (f : ComplexSpace (s + p) → ℂ[X]) (η : ComplexSpace p) : ℂ[X] :=
  ∑ l ∈ Finset.range (bound + 1),
    monomial l (profileTaylorCoefficient μ (fun x => (f x).coeff l) η)
