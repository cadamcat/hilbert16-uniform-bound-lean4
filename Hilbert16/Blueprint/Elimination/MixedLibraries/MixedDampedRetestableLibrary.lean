import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Libraries

/-!
# `mixed_damped_retestable_library`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- Construct the damped mixed library on all three ratio regimes. Use the
actual tree/cluster functions for comparable and small slopes, and the
same-field compatible one-sided charts for fast damping. The latter are
compared at the midpoint, then replaced by their full-ring canonical
Gevrey coefficients on the transverse ratio fringe. Moving charge cutoffs
and optimal orders are retired only while their exact log formulas are
retained. Fixed positive input rooms precede all kernels and requests; they are a
fixed fraction, depending only on the room data, of the tree and chart rooms.
The output includes exact old-leaf finite-Taylor retest diagrams.
Source: `08-mixed.tex:209–517,707–1423,1491–1570`. -/
theorem mixed_damped_retestable_library : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : MixedSpec} (_ : S.damped = true) (G : MixedTreeCoefficients S)
      (_ : MixedClusterCalculus) (F : MixedFastChartLibrary S),
    ∃ B : MixedDampedLibrarySize G F,
      κ (mixedRoomData S) * min G.amplitude F.amplitude ≤ B.amplitude ∧
      κ (mixedRoomData S) * min G.inputRadius F.stateRadius ≤ B.inputRadius ∧
      κ (mixedRoomData S) * min G.parameterRadius F.parameterRadius ≤ B.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
        B.Compatible C → Nonempty (RetestablePrimitiveLibrary (.mixed S C)) := @_root_.Hilbert16.Blueprint.Packages.mixed_damped_retestable_library_proof
