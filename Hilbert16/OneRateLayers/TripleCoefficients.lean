import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Taylor coefficients in three complex variables
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The Taylor coefficient of a function of three complex variables at the
origin, for the multi-index `α`. -/
def tripleCoefficient (f : ComplexSpace 3 → ℂ) (α : Fin 3 → ℕ) : ℂ :=
  complexProfileJet ((List.finRange 3).flatMap fun i => List.replicate (α i) i) f 0 /
    ∏ i, ((α i).factorial : ℂ)

/-- Multi-indices of total degree at most `K` in the first two variables and
degree below `J` in the last. -/
def reducedIndexSet (K J : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.range (K + J + 1)).filter
    fun α => α 0 + α 1 ≤ K ∧ α 2 < J

end Hilbert16.OneRateLayers
