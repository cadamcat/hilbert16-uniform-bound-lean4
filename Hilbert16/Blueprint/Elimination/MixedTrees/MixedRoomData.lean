import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedRoomData`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The numerical data of a mixed specification on which its explicit rooms
may depend: the rate lists, the dimensions, the slope and the field bound and
radii, but neither the field itself nor the centers of its boxes.
Source: `08-mixed.tex:54–64,502–517`. -/
structure MixedRoomData where
  damped : Bool
  left : MixedRateList
  right : MixedRateList
  ordinaryDimension : ℕ
  fieldBound : ℝ
  slopeLimit : ℝ
  fastLower : ℝ
  stateRadius : ℝ
  parameterRadius : ℝ
  profileRadius : ℝ
