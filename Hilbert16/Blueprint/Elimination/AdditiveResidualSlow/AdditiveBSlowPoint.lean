import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBSlowPoint`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Decode the independent layout `(profiles, clock correction, state,
ordinary parameters)` without substituting a state trajectory. -/
def additiveBSlowPoint (S : AdditiveBSpec) (q w : ℂ) (z : AdditiveBSlowArguments S) :
    AdditiveBPoint S :=
  ((q, w, Fin.append
    (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i))
    (fun i => z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))),
    z (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))))
