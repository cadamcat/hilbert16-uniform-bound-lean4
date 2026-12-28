import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveSlowWeight`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- The clock correction `Z = δ q / w` is differentiated with the slow
profiles, at fixed independent anchors. Source: `06-additive.tex:35–42,475–480`. -/
def additiveSlowWeight (S : SlowProfileList) : Fin (S.count + 1) → ℚ :=
  Fin.append S.exponent (fun _ : Fin 1 => -1)
