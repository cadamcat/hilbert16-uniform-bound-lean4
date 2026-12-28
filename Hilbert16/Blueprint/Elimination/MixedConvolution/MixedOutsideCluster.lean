import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedOutsideCluster`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The actual outside-cluster product of the ordered cost list.
Source: `08-mixed.tex:453–466`. -/
def mixedOutsideCluster {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (t δ : ℂ) : ℂ :=
  ∏ j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν,
    (t + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * δ)⁻¹
