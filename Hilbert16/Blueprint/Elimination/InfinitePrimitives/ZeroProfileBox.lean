import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box

/-!
# `RadialSlowCoefficients.zeroProfileBox`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

def RadialSlowCoefficients.zeroProfileBox {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) : Set (ComplexSpace (S.count + 1 + p)) :=
  {z | zeroPositiveArguments S z ∈ C.box 1}
