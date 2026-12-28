import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ZeroConstantPrimitive
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `rationalResonanceInverse`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- The actual canonical inverse of `c + ∂L` on polynomials. At a zero
rational resonance the integration constant is fixed to zero.
Source: `06-additive.tex:795–811`. -/
def rationalResonanceInverse (c : ℚ) (P : ℂ[X]) : ℂ[X] :=
  if c = 0 then zeroConstantPrimitive P else
    ∑ l ∈ Finset.range (P.natDegree + 1),
      C (((-1 : ℂ) ^ l) / ((c : ℂ) ^ (l + 1))) *
        ((Polynomial.derivative : ℂ[X] → ℂ[X])^[l]) P
