import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `complexProfileJet`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- Independent complex profile derivatives. The ordinary parameter slots
are frozen before extracting a profile Taylor coefficient. -/
def complexProfileJet {s : ℕ} (word : List (Fin s))
    (f : ComplexSpace s → ℂ) : ComplexSpace s → ℂ :=
  match word with
  | [] => f
  | i :: rest => fun X => fderiv ℂ (complexProfileJet rest f) X (Pi.single i 1)
