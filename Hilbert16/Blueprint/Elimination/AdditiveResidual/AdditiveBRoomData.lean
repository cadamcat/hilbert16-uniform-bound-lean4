import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBRoomData`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The finite data on which the fixed room constants of the residual additive
model depend: the slow exponent list, the two charge lists with their rational
powers, the ordinary dimension, and the field bound measured in units of the
state radius. They do not depend on the field function, the state or
parameter centers, the radii themselves, kernels, lengths or requests.
Source: `06-additive.tex:11–15,365–415,410–430`; `10-terminal.tex:76–80`. -/
structure AdditiveBRoomData where
  slow : SlowProfileList
  left : ChargeList
  right : ChargeList
  leftPower : Fin left.count → ℚ
  rightPower : Fin right.count → ℚ
  ordinaryDimension : ℕ
  boundRatio : ℝ
