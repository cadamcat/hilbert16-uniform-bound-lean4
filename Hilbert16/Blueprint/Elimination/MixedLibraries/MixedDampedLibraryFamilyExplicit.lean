import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedConvolutionClusters
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastCompatibleCharts
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedRetestableLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixed_damped_library_family_explicit`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

/-- The damped mixed libraries have explicit rooms: one positive function of
the room data bounds every room from below, before any kernel, certificate or
request. Source: `08-mixed.tex:41–64,209–517,707–1423`. -/
theorem mixed_damped_library_family_explicit : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, S.damped = true → ∃ B : MixedLibraryBounds S,
      κ (mixedRoomData S) ≤ B.amplitude ∧ κ (mixedRoomData S) ≤ B.inputRadius ∧
      κ (mixedRoomData S) ≤ B.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
        B.Compatible C → Nonempty (RetestablePrimitiveLibrary (.mixed S C)) := by
  obtain ⟨κT, hκT, hG⟩ := Packages.mixed_tree_coefficients
  obtain ⟨κF, hκF, hF⟩ := Packages.mixed_fast_compatible_charts
  obtain ⟨κL, hκL, hL⟩ := Packages.mixed_damped_retestable_library
  obtain ⟨Q⟩ := Packages.mixed_convolution_clusters
  refine ⟨fun D => κL D * min (κT D) (κF D), fun D => mul_pos (hκL D) (lt_min (hκT D) (hκF D)),
    fun S h => ?_⟩
  obtain ⟨G, hGa, hGi, hGp⟩ := hG S
  obtain ⟨F, hFa, hFi, hFp⟩ := hF S h
  obtain ⟨B, hBa, hBi, hBp, hB⟩ := hL h G Q F
  have hk := (hκL (mixedRoomData S)).le
  refine ⟨B.toMixedTreeLibrarySize.toMixedLibraryBounds, ?_, ?_, ?_, hB⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_min hGa hFa) hk) hBa
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_min hGi hFi) hk) hBi
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_min hGp hFp) hk) hBp
