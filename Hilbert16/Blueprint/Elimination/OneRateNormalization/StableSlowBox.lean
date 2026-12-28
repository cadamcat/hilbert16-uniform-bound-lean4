import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `stableSlowBox`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def stableSlowBox (S : StableSpec) (timeRadius parameterRadius : ℝ) : Set (StableSlowPoint S) :=
  {x | (∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < timeRadius) ∧
    ‖x.2 - complexify S.parameterCenter‖ < parameterRadius}
