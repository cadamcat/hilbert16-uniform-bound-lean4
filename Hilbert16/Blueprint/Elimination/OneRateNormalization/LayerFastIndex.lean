import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension

/-!
# `LayerFastIndex`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

abbrev LayerFastIndex (S : LayerSpec) := Fin (layerFastDimension S) → ℕ
