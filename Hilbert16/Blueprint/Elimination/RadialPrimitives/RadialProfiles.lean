import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `radialProfiles`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

/-- Positive profiles use unscaled coefficients `τ`; the other slots are
their independent inner amplitudes. Source: `06-additive.tex:308–311,666–694`. -/
def radialProfiles (S : SlowProfileList) (q w : ℝ)
    (z : ComplexSpace (S.count + 1)) : ComplexSpace (S.count + 1) :=
  fun i => z i * (if 0 < additiveSlowWeight S i then
    (Real.rpow w (additiveSlowWeight S i : ℝ) : ℂ)
    else (Real.rpow (w / q) (additiveSlowWeight S i : ℝ) : ℂ))
