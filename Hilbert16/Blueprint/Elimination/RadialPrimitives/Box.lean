import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients

/-!
# `RadialSlowCoefficients.box`

One declaration of `Hilbert16.Blueprint.Elimination.RadialPrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators

def RadialSlowCoefficients.box {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) (R : ℝ) : Set (ComplexSpace (S.count + 1 + p)) :=
  radialProfileBox S A.parameterCenter C.profileRadius C.parameterRadius R
