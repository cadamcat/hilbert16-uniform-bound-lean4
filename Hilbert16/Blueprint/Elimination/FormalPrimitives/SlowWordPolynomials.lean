import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `SlowWordPolynomials`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

abbrev SlowWordPolynomials (s p : ℕ) :=
  ℕ → ℕ → ℕ → ComplexSpace (s + p) → ℂ[X]
