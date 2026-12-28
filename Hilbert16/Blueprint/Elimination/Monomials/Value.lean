import Hilbert16.Blueprint.Elimination.Monomials.CurrentMonomial
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `CurrentWidth.value`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k}

def CurrentWidth.value {C : CurrentScaleChart F n} (W : CurrentWidth C)
    (q : ℕ) (x : Space (n + k)) : ℝ :=
  currentMonomial C W.exponent q x * Real.exp (-(W.logRemainder q x 0))
