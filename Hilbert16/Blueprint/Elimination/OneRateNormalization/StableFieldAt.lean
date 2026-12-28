import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `stableFieldAt`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def stableFieldAt (S : StableSpec) (x : StableSlowPoint S) (v : ℂ) : ℂ :=
  S.field.value (Fin.append (Fin.append (fun _ : Fin 1 => x.1) (fun _ : Fin 1 => v)) x.2)
