import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost

/-!
# `mixedCollisionCluster`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedCollisionCluster {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) :
    Finset (Fin (r + 1)) := by
  classical
  exact Finset.univ.filter (fun j => mixedMainCost cost c₀ j = ν)
