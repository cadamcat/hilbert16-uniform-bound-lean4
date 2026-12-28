import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `transverseCenter`

One declaration of `Hilbert16.Blueprint.Elimination.TaylorAtoms`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Set the transverse independent input to zero, retaining every other slot. -/
def transverseCenter {n : ℕ} (slot : Fin n) (x : Space n) : Space n :=
  Function.update x slot 0
