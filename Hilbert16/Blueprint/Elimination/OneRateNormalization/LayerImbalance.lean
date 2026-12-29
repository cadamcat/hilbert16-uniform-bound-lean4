import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge

/-!
# `layerImbalance`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Charge subtraction takes place before casting to the coefficient field. -/
def layerImbalance (S : LayerSpec) (μ : LayerFastIndex S) : ℤ :=
  (layerRightCharge S μ : ℤ) - (layerLeftCharge S μ : ℤ)
