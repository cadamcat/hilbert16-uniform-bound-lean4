import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `OrderedMixedTree.homogeneousCost`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Number of homogeneous propagators crossing this gap, including the
root-to-output edge and every input leaf. -/
def OrderedMixedTree.homogeneousCost {S : MixedSpec} (T : OrderedMixedTree S)
    (gap : Fin (T.eventCount + 1)) : ℚ :=
  (if gap.val = T.eventCount then 1 else 0) + ∑ parent,
    ((T.children parent).map (fun child => match child with
      | none => if gap.val ≤ parent.val then (1 : ℚ) else 0
      | some i => if i.val < gap.val ∧ gap.val ≤ parent.val then 1 else 0)).sum
