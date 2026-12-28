import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.Elimination.Monomials.Value
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `CurrentWidth.atAnchor`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k}

def CurrentWidth.atAnchor {C : CurrentScaleChart F n} (W : CurrentWidth C) : ℕ → ℝ :=
  fun q => W.value q (C.point q)
