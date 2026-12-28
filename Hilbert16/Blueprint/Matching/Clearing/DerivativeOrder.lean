import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Systems

/-!
# `derivativeOrder`

One declaration of `Hilbert16.Blueprint.Matching.Clearing`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace OpenSystem.Expression

variable {a n m extra : ℕ} {S : OpenSystem a n m}

def derivativeOrder : Expression S extra → ℕ
  | .constant _ | .coordinate _ | .equation _ | .margin _ => 0
  | .add f g | .mul f g => max (derivativeOrder f) (derivativeOrder g)
  | .inv f => derivativeOrder f
  | .differentiate _ f => derivativeOrder f + 1
