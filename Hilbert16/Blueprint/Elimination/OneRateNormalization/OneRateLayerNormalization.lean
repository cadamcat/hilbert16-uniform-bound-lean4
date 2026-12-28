import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Normalization

/-!
# `one_rate_layer_normalization`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Construct the unique balanced/imbalanced formal normalization of the
actual rectified field. Fixed-side convolution, charge division and
weighted slow derivatives give common positive fast/state rooms and
Gevrey-1 majorants for every requested full opposite tail.
Source: `07-regular.tex:184–303`. -/
theorem one_rate_layer_normalization {S : LayerSpec} (R : LayerRectification S) :
    Nonempty (LayerFormalNormalization R) := _root_.Hilbert16.Blueprint.Packages.one_rate_layer_normalization_proof ..
