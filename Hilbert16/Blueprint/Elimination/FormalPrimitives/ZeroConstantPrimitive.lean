import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `zeroConstantPrimitive`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- Zero-constant integration in the resonant logarithm variable. All
division takes place in the coefficient field. -/
def zeroConstantPrimitive (P : ℂ[X]) : ℂ[X] :=
  ∑ l ∈ Finset.range (P.natDegree + 1),
    monomial (l + 1) (P.coeff l / ((l + 1 : ℕ) : ℂ))
