import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ForestRootsOne
/-!
# Ordered trees as forests with one root slot
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

/-- The ordered tree of a forest with one root slot and at least one event. -/
def MixedForest.toTree {r : ℕ} (G : MixedForest S (r + 1) 1) : OrderedMixedTree S where
  eventCount := r + 1
  event_positive := Nat.succ_pos r
  index := G.index
  children := G.children
  chronological := G.chronological
  occurrence := G.one_root.2
  no_undamped_input := fun h => (G.no_undamped_input h).1
  fast_event := G.fast_event

end Hilbert16.MixedLayers
