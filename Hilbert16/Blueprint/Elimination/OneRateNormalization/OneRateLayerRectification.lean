import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Rectification

/-!
# `one_rate_layer_rectification`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Extend the actual regular base flow to a common complex room and
rectify the original layer field there. Preserve the independent state
and ordinary parameters and the actual endpoint base-flow operation.
Source: `07-regular.tex:68–81`. -/
theorem one_rate_layer_rectification (S : LayerSpec) :
    Nonempty (LayerRectification S) := _root_.Hilbert16.Blueprint.Packages.one_rate_layer_rectification_proof ..
