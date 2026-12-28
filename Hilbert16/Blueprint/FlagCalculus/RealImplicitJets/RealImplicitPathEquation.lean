import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `realImplicitPathEquation`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicitJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

/-- The actual equation after an independently specified real source path
is substituted, with the unknown inputs still independent. -/
def realImplicitPathEquation (P : RealRegularImplicitProblem p q)
    (path : ℝ → Space p) (z : Space (1 + q)) : Space q :=
  P.equation (Fin.append (path (z 0)) (fun j => z (Fin.natAdd 1 j)))
