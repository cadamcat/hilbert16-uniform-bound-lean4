import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedConvolutionClusters
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastCompatibleCharts
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedRetestableLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedUndampedRetestableLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixed_library_family`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

/-- The final library family composes the actual original coefficient and
chart constructors. Both branches return the exact shared retest carrier
for the SAME independent kernel and model certificate.
Source: `08-mixed.tex:41–64,209–1423`. -/
theorem mixed_library_family (S : MixedSpec) :
    ∃ B : MixedLibraryBounds S, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → Nonempty (RetestablePrimitiveLibrary (.mixed S C)) := by
  obtain ⟨_, _, hG⟩ := Packages.mixed_tree_coefficients
  obtain ⟨G, -⟩ := hG S
  obtain ⟨Q⟩ := Packages.mixed_convolution_clusters
  cases h : S.damped with
  | false =>
    obtain ⟨B, hB⟩ := Packages.mixed_undamped_retestable_library h G Q
    exact ⟨B.toMixedLibraryBounds, hB⟩
  | true =>
    obtain ⟨_, _, hF⟩ := Packages.mixed_fast_compatible_charts
    obtain ⟨F, -⟩ := hF S h
    obtain ⟨_, _, hL⟩ := Packages.mixed_damped_retestable_library
    obtain ⟨B, -, -, -, hB⟩ := hL h G Q F
    exact ⟨B.toMixedTreeLibrarySize.toMixedLibraryBounds, hB⟩
