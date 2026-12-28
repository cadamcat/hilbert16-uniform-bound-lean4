import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus

/-!
# The statement of `mixed_convolution_clusters`

The type of one declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.mixed_convolution_clusters`. -/
def mixed_convolution_clusters_wiredStatement : Prop :=
  Nonempty MixedClusterCalculus
