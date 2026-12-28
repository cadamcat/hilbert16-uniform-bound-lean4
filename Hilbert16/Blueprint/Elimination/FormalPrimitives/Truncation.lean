import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `FormalSlowPrimitives.truncation`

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

/-- Evaluation of a formal word at an actual lifted logarithm, retaining its
explicit rational power. No branch of a logarithm is silently substituted. -/
def FormalSlowPrimitives.truncation {S : SlowProfileList} {p length : ℕ}
    {A : AdditiveSlowSeries S p length} (B : FormalSlowPrimitives A)
    (i k J : ℕ) (x : ComplexSpace (S.count + 1 + p)) (logW logQ : ℂ) : ℂ :=
  Complex.exp ((slowWordDegree A.degree i k : ℂ) * logW) *
    ∑ j ∈ Finset.range J, Complex.exp (-logW) ^ j *
      (B.polynomial i k j x).eval (logW - logQ)
