import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBTailRequest.dimension`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def AdditiveBTailRequest.dimension {S : AdditiveBSpec} : AdditiveBTailRequest S → ℕ
  | .left _ => S.right.count
  | .right _ => S.left.count
