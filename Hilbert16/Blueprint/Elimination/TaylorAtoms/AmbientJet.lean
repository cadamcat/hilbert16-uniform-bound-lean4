import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `ambientJet`

One declaration of `Hilbert16.Blueprint.Elimination.TaylorAtoms`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A word of independent real partial derivatives. -/
def ambientJet {n : ℕ} (word : List (Fin n)) (f : Space n → ℝ) : Space n → ℝ :=
  match word with
  | [] => f
  | i :: rest => fun x => fderiv ℝ (ambientJet rest f) x (Pi.single i 1)
