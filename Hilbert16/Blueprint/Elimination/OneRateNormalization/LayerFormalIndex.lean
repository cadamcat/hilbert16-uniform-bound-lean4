import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.PrimitiveModels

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
