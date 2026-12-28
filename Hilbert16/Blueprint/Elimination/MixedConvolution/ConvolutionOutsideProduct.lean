import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `convolutionOutsideProduct`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def convolutionOutsideProduct {r : ℕ} (a : Fin (r + 1) → ℂ) (v t : ℂ) : ℂ := by
  classical
  exact ∏ j : Fin (r + 1), if a j = v then 1 else (t + a j - v)⁻¹
