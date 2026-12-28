import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedConvolutionClustersStatement
import Hilbert16.MixedLayers.Pending.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.Pending.ConvolutionEntire
import Hilbert16.MixedLayers.Pending.ConvolutionSeparated
/-!
# Exact convolution and collision-cluster identities

The ordered exponential convolution is the normalized contour integral of
`exp (s L) / ∏ (s + a_j)` over a circle enclosing every cost. Splitting the
rational factor into its principal parts gives the separated residue formula;
grouping the principal parts by main charge and rescaling each cluster circle
by the clock gives the whole-cluster formula.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The exact analytic identities of the ordered convolution. -/
theorem mixedClusterCalculus : MixedClusterCalculus where
  entire := exponentialConvolution_entire
  cluster_analytic := mixedClusterContribution_analytic
  clustered := exponentialConvolution_clustered
  separated := exponentialConvolution_separated

end Hilbert16.MixedLayers

namespace Hilbert16.Blueprint.Packages

/-- The ordered exponential convolution identities with collisions retained.
Source: `08-mixed.tex:326–356,453–492,529–569`. -/
theorem mixed_convolution_clusters_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.mixed_convolution_clusters_wiredStatement :=
  ⟨Hilbert16.MixedLayers.mixedClusterCalculus⟩

#print axioms Hilbert16.Blueprint.Packages.mixed_convolution_clusters_proof

end Hilbert16.Blueprint.Packages
