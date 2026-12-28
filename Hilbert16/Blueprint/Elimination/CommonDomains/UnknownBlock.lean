import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `unknownBlock`

One declaration of `Hilbert16.Blueprint.Elimination.CommonDomains`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

def unknownBlock {n p : ℕ} (z : Space (n + p)) : Space p :=
  fun j => z (Fin.natAdd n j)
