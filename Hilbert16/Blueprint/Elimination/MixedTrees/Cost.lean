import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `OrderedMixedTree.cost`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact rational pair `(A,B)` in the gap action `A*L+B*W`.
Left factors act before their event and right factors after it.
Source: `08-mixed.tex:326–337,363–382`. -/
def OrderedMixedTree.cost {S : MixedSpec} (T : OrderedMixedTree S)
    (gap : Fin (T.eventCount + 1)) : ℚ × ℚ :=
  (∑ parent, if gap.val ≤ parent.val then mixedLeftCost S false (T.index parent)
      else mixedRightCost S false (T.index parent),
    (∑ parent, if gap.val ≤ parent.val then mixedLeftCost S true (T.index parent)
      else mixedRightCost S true (T.index parent)) +
        if S.damped then T.homogeneousCost gap else 0)
