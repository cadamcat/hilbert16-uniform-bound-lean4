import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedRightCost`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedRightCost (S : MixedSpec) (slope : Bool) (μ : MixedFastIndex S) : ℚ :=
  ∑ j, (if slope then S.right.slope j else S.right.intercept j) *
    (μ (Fin.natAdd S.left.count j) : ℚ)
