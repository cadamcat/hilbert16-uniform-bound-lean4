import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `OrderedMixedTree.inputCount`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def OrderedMixedTree.inputCount {S : MixedSpec} (T : OrderedMixedTree S) : ℕ :=
  ∑ parent, (T.children parent).count none
