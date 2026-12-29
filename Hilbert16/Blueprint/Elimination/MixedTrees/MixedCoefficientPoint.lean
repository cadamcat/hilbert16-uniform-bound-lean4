import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedCoefficientPoint`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

abbrev MixedCoefficientPoint (S : MixedSpec) :=
  ComplexSpace S.left.count × ComplexSpace S.right.count × ℂ × ComplexSpace S.ordinaryDimension
