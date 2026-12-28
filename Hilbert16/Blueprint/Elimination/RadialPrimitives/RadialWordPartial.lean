import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `radialWordPartial`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

def radialWordPartial {S : SlowProfileList} {p length : ℕ}
    {A : AdditiveSlowSeries S p length} (B : FormalSlowPrimitives A)
    (i k J : ℕ) (q w : ℝ) (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  B.truncation i k J (radialArguments S q w z) (Real.log w : ℂ) (Real.log q : ℂ)
