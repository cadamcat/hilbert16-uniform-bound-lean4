import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `LayerTailRequest.index`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def LayerTailRequest.index {S : LayerSpec} (r : LayerTailRequest S)
    (ν : Fin r.dimension → ℕ) : LayerFastIndex S :=
  match r with
  | .left m => Fin.append m ν
  | .right n => Fin.append ν n
