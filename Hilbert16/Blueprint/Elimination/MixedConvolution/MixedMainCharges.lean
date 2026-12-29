import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost

/-!
# `mixedMainCharges`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedMainCharges {r : ℕ} (cost : MixedCostList r) (c₀ : ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (mixedMainCost cost c₀)
