import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `FormalSlowPrimitives.inner_truncation`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Polynomial

/-- At the inner endpoint the logarithm is zero, so the normalized slow
series uses exactly the constant log coefficients consumed by the inner
kernel estimates. Source: `06-additive.tex:773–779,948–949`. -/
theorem FormalSlowPrimitives.inner_truncation {S : SlowProfileList} {p length : ℕ}
    {A : AdditiveSlowSeries S p length} (B : FormalSlowPrimitives A)
    (i k J : ℕ) (x : ComplexSpace (S.count + 1 + p)) (logQ : ℂ) :
    B.truncation i k J x logQ logQ =
      Complex.exp ((slowWordDegree A.degree i k : ℂ) * logQ) *
        ∑ j ∈ Finset.range J, Complex.exp (-logQ) ^ j * (B.polynomial i k j x).coeff 0 := by
  simp [FormalSlowPrimitives.truncation, ← Polynomial.coeff_zero_eq_eval_zero]
