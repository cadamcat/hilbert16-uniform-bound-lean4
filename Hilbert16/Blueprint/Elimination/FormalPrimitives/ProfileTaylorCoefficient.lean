import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `profileTaylorCoefficient`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

def profileTaylorCoefficient {s p : ℕ} (μ : Fin s → ℕ)
    (f : ComplexSpace (s + p) → ℂ) (η : ComplexSpace p) : ℂ :=
  complexProfileJet
      ((List.finRange s).flatMap (fun i => List.replicate (μ i) i))
      (fun X => f (Fin.append X η)) 0 /
    ∏ i : Fin s, ((μ i).factorial : ℂ)
