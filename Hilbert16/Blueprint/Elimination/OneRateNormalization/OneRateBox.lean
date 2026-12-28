import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems

/-!
# `oneRateBox`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def oneRateBox {p : ℕ} (stateCenter : ℝ) (parameterCenter : Space p)
    (timeRadius stateRadius parameterRadius : ℝ) : Set (OneRatePoint p) :=
  {x | (∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < timeRadius) ∧
    ‖x.2.1 - (stateCenter : ℂ)‖ < stateRadius ∧
    ‖x.2.2 - complexify parameterCenter‖ < parameterRadius}
