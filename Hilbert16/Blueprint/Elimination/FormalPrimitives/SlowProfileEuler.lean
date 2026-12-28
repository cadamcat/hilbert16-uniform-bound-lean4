import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `slowProfileEuler`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

def slowProfileEuler {s p : ℕ} (r : Fin s → ℚ)
    (f : ComplexSpace (s + p) → ℂ) (x : ComplexSpace (s + p)) : ℂ :=
  ∑ i : Fin s, (r i : ℂ) * x (Fin.castAdd p i) *
    fderiv ℂ f x (Pi.single (Fin.castAdd p i) 1)
