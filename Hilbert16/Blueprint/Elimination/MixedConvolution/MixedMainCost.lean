import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedMainCost`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedMainCost {r : ℕ} (cost : MixedCostList r) (c₀ : ℝ) (j : Fin (r + 1)) : ℝ :=
  (cost j).1 + c₀ * (cost j).2
