import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveSlowSeries`

One declaration of `Hilbert16.Blueprint.Elimination.FormalPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Polynomial
open scoped BigOperators

/-- Actual analytic coefficient functions of a finite list of slow entries.
Their common larger profile and ordinary boxes and Gevrey constant precede
all slow orders. Ordinary state derivatives may already be entries in this
finite list. Source: `06-additive.tex:296–311,735–749,791–794`. -/
structure AdditiveSlowSeries (S : SlowProfileList) (p length : ℕ) where
  degree : Fin length → ℚ
  parameterCenter : ComplexSpace p
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  coefficient : Fin length → ℕ → ComplexSpace (S.count + 1 + p) → ℂ
  analytic : ∀ e j, AnalyticOnNhd ℂ (coefficient e j)
    {x | ‖fun i : Fin (S.count + 1) => x (Fin.castAdd p i)‖ < profileRadius ∧
      ‖(fun i : Fin p => x (Fin.natAdd (S.count + 1) i)) - parameterCenter‖ <
        parameterRadius}
  constant : ℝ
  constant_positive : 0 < constant
  gevrey : ∀ e j x,
    ‖fun i : Fin (S.count + 1) => x (Fin.castAdd p i)‖ < profileRadius →
    ‖(fun i : Fin p => x (Fin.natAdd (S.count + 1) i)) - parameterCenter‖ <
      parameterRadius →
    ‖coefficient e j x‖ ≤ constant ^ (j + 1) * (j.factorial : ℝ)
