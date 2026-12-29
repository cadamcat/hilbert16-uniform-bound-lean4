import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex

/-!
# `layerFormalIndex`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def layerFormalIndex (S : LayerSpec) (j : ℕ) (μ : LayerFastIndex S) :
    Fin ((layerFastDimension S) + 1) → ℕ := Fin.append μ (fun _ : Fin 1 => j)
