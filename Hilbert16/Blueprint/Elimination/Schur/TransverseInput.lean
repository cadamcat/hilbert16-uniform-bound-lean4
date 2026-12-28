import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `transverseInput`

One declaration of `Hilbert16.Blueprint.Elimination.Schur`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

def transverseInput {n : ℕ} (x : Space (n + 1)) : ℝ :=
  x (Fin.natAdd n 0)
