import Hilbert16.Blueprint.Systems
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

/-- The value of `one` is `1`.
Sketch: unfold `one`, `TaylorTerm.one`, `TaylorTerm.value`, `weight`; all sums
are over zero vectors, so `simp`. -/
theorem TaylorSeries.value_one (v : TermValuation m d) (Z : ℂ) :
    TaylorSeries.value v Z (TaylorSeries.one : TaylorSeries m d) = 1 := by
  simp [TaylorSeries.one, TaylorSeries.value, TaylorSeries.weight,
    TaylorTerm.one, TaylorTerm.value]

end Hilbert16.ExponentialMonomial
