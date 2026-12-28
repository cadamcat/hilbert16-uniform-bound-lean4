import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveARoomData`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The finite data on which the fixed room constants of the damped additive
model depend: the slow exponent list, the ordinary dimension, the damping
sign, and the field bound measured in units of the state radius. They do not
depend on the field function, the parameter center, the radii themselves,
kernels, lengths or requests.
Source: `06-additive.tex:11–15,410–430`; `10-terminal.tex:76–80`. -/
structure AdditiveARoomData where
  slow : SlowProfileList
  ordinaryDimension : ℕ
  sign : ℝ
  boundRatio : ℝ
