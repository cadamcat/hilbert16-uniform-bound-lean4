import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedLeftCost`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedLeftCost (S : MixedSpec) (slope : Bool) (μ : MixedFastIndex S) : ℚ :=
  ∑ j, (if slope then S.left.slope j else S.left.intercept j) *
    (μ (Fin.castAdd S.right.count j) : ℚ)
