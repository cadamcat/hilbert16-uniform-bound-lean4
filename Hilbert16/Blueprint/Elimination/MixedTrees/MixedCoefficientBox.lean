import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedCoefficientBox`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedCoefficientBox (S : MixedSpec) (amplitude inputRadius parameterRadius : ℝ) :
    Set (MixedCoefficientPoint S) :=
  {x | ‖x.1‖ < amplitude ∧ ‖x.2.1‖ < amplitude ∧
    ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < inputRadius ∧
    ‖x.2.2.2 - complexify S.parameterCenter‖ < parameterRadius}
