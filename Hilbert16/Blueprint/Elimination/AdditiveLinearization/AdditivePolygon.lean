import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additivePolygon`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The lower polygon is the reflection of the upper one. Its inner
obstacle is measured at a frozen representative of the inner modulus.
Source: `06-additive.tex:193–213`. -/
def additivePolygon (factor slope obstacle tilt q R : ℝ) (upper : Bool) : Set ℂ :=
  {w | -factor * R < w.re ∧ w.re < factor * R ∧
    |w.im| < slope * (factor * R - |w.re|) ∧
    obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)}
