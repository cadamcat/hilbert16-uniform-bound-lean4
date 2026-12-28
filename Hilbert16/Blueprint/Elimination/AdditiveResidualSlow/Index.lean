import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBTailRequest.index`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def AdditiveBTailRequest.index {S : AdditiveBSpec} (r : AdditiveBTailRequest S)
    (ν : Fin r.dimension → ℕ) : AdditiveFastIndex S :=
  match r with
  | .left m => Fin.append m ν
  | .right n => Fin.append ν n
