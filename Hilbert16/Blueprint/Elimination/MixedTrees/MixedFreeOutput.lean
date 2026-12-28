import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedFreeOutput`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedFreeOutput (S : MixedSpec) (W : ℂ) (x : MixedCoefficientPoint S) : ℂ :=
  if S.damped then Complex.exp (-W) * x.2.2.1 else x.2.2.1
