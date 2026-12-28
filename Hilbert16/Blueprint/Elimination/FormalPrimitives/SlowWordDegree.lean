import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `slowWordDegree`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- The explicit power of the consecutive subword `[i,k)` in logarithmic
time. No unrestricted matrix flow is introduced. -/
def slowWordDegree {length : ℕ} (d : Fin length → ℚ) (i k : ℕ) : ℚ :=
  ∑ e : Fin length, if i ≤ e.val ∧ e.val < k then d e else 0
