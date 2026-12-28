import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `radialProfileBox`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

/-- The same independent box works on the whole interval `q ≤ w ≤ R`.
The positive-profile radius is scaled only by the frozen outer anchor. -/
def radialProfileBox (S : SlowProfileList) {p : ℕ} (η : ComplexSpace p)
    (profileRadius parameterRadius R : ℝ) : Set (ComplexSpace (S.count + 1 + p)) :=
  {z | ‖fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
      (if 0 < additiveSlowWeight S i then
        (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ < profileRadius ∧
    ‖(fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η‖ < parameterRadius}
