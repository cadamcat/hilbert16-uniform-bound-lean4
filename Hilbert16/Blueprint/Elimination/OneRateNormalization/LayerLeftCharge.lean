import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex

/-!
# `layerLeftCharge`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def layerLeftCharge (S : LayerSpec) (μ : LayerFastIndex S) : ℕ :=
  ∑ i, S.left.weight i * μ (Fin.castAdd S.right.count i)
