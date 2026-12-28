import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-!
# Algebra of Taylor values
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

/-- Values of series are additive.
Sketch: `List.map_append` and `List.sum_append`. -/
theorem TaylorSeries.value_append (v : TermValuation m d) (Z : ℂ) (x y : TaylorSeries m d) :
    TaylorSeries.value v Z (x ++ y) = TaylorSeries.value v Z x + TaylorSeries.value v Z y := by
  simp [TaylorSeries.value, List.map_append, List.sum_append]

end Hilbert16.ExponentialMonomial
