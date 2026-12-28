import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveImbalance`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Subtraction is in the integer charge group. -/
def additiveImbalance (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℤ :=
  (additiveRightCharge S μ : ℤ) - (additiveLeftCharge S μ : ℤ)
