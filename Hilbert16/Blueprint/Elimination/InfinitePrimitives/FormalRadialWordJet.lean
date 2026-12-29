import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial

/-!
# `formalRadialWordJet`

One declaration of `Hilbert16.Blueprint.Elimination.InfinitePrimitives`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter MeasureTheory
open scoped BigOperators Topology

def formalRadialWordJet {S : SlowProfileList} {p length : ℕ}
    {A : AdditiveSlowSeries S p length} (B : FormalSlowPrimitives A)
    (i k J : ℕ) (word : List (Fin (S.count + 1 + p))) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  complexProfileJet word (radialWordPartial B i k J q w) (zeroPositiveArguments S z)
