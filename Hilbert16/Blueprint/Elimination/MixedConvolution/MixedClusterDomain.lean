import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedClusterDomain`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The fixed circle contains this whole cluster and excludes every other
pole, with strict room. No separation within the cluster is required. -/
def mixedClusterDomain {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ) : Set (ℂ × ℂ) :=
  {x | x.1 ≠ 0 ∧ 0 < radius ∧ ∀ j,
    if mixedMainCost cost c₀ j = ν then ‖((cost j).2 : ℂ) * x.2‖ < radius else
      radius < ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * x.1 + ((cost j).2 : ℂ) * x.2‖}
