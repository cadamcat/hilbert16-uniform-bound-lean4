import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `layerRightCharge`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def layerRightCharge (S : LayerSpec) (μ : LayerFastIndex S) : ℕ :=
  ∑ i, S.right.weight i * μ (Fin.natAdd S.left.count i)
