import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `realTimeUnknownPoint`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicitJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

def realTimeUnknownPoint (u : ℝ) (x : Space q) : Space (1 + q) :=
  Fin.append (fun _ : Fin 1 => u) x
