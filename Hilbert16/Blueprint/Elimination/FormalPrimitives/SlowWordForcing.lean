import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordPolynomials
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `slowWordForcing`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- The finite convolution for `c_e` times the shorter-word primitive at
one fixed slow order. Source: `06-additive.tex:747–748,791–794,854–857`. -/
def slowWordForcing {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length)
    (B : SlowWordPolynomials (S.count + 1) p) (e : Fin length)
    (k j : ℕ) (x : ComplexSpace (S.count + 1 + p)) : ℂ[X] :=
  ∑ a ∈ Finset.range (j + 1), C (A.coefficient e a x) * B (e.val + 1) k (j - a) x
