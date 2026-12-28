import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `radialPower`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

/-- Rational powers on the positive radial path, expressed through its
specified real logarithm. -/
def radialPower (d : ℚ) (w : ℝ) : ℂ :=
  Complex.exp ((d : ℂ) * (Real.log w : ℂ))
