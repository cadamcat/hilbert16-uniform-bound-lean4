import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additiveBSlowState`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def additiveBSlowState (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) (u : ℂ) :
    AdditiveBSlowArguments S :=
  Fin.append (fun i => x (Fin.castAdd (1 + S.ordinaryDimension) i))
    (Fin.append (fun _ : Fin 1 => u)
      (fun i => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))))
