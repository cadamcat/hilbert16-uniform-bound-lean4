import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `LayerTailRequest.dimension`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def LayerTailRequest.dimension {S : LayerSpec} : LayerTailRequest S → ℕ
  | .left _ => S.right.count
  | .right _ => S.left.count
