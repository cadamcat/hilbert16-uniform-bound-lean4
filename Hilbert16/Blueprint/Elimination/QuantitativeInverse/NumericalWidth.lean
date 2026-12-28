import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Systems

/-!
# `NumericalWidth`

One declaration of `Hilbert16.Blueprint.Elimination.QuantitativeInverse`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A positive numerical width tending to zero. -/
structure NumericalWidth where
  value : ℕ → ℝ
  positive : ∀ q, 0 < value q
  small : ∀ q, value q ≤ 1
  tends_zero : Tendsto value atTop (𝓝 0)
