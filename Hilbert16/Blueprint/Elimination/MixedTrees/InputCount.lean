import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree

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
