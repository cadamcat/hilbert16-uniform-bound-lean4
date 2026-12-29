import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `convolutionCostValues`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def convolutionCostValues {r : ℕ} (a : Fin (r + 1) → ℂ) : Finset ℂ := by
  classical
  exact Finset.univ.image a
