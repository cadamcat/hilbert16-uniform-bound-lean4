import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.DerivativeOrder
import Hilbert16.Blueprint.Systems

/-!
# `OpenSystem.Generated.demandOrder`

One declaration of `Hilbert16.Blueprint.Matching.Clearing`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace OpenSystem.Expression

variable {a n m extra : ℕ} {S : OpenSystem a n m}

end OpenSystem.Expression

def OpenSystem.Generated.demandOrder {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) : ℕ :=
  ((G.equations ++ G.margins).map OpenSystem.Expression.derivativeOrder).foldr max 0
