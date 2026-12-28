import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `radialSlowPartial`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

/-- The slow polynomial uses the actual coefficient functions of the
previous formal construction, evaluated on the current profiles. -/
def radialSlowPartial {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) (e : Fin length) (J : ℕ) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  ∑ j ∈ Finset.range J, Complex.exp (-(Real.log w : ℂ)) ^ j *
    A.coefficient e j (radialArguments S q w z)
