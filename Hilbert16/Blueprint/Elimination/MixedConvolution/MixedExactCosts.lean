import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedExactCosts`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedExactCosts {r : ℕ} (cost : MixedCostList r) (L W : ℂ) : Fin (r + 1) → ℂ :=
  fun j => ((cost j).1 : ℂ) + (W / L) * ((cost j).2 : ℂ)
