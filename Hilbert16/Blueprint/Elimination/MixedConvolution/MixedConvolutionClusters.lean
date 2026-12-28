import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Convolution

/-!
# `mixed_convolution_clusters`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Prove the ordered exponential convolution identities with collisions
retained. Entire dependence permits repeated costs. Whole comparable
clusters use their fixed contour integral; separation uses exact finite
derivatives of the same rational outside product, with every exponential
shift and clock power retained explicitly.
Source: `08-mixed.tex:326–356,453–492,529–569`. -/
theorem mixed_convolution_clusters : Nonempty MixedClusterCalculus := @_root_.Hilbert16.Blueprint.Packages.mixed_convolution_clusters_proof
