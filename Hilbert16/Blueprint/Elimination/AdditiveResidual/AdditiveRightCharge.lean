import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveRightCharge`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveRightCharge (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℕ :=
  ∑ i, S.right.weight i * μ (Fin.natAdd S.left.count i)
