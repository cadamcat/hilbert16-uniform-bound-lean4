import Mathlib.Util.TermReduce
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

/-!
# The statement of `mixed_damped_retestable_library`

The type of one declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.mixed_damped_retestable_library`. -/
def mixed_damped_retestable_library_wiredStatement : Prop :=
  ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : MixedSpec} (_ : S.damped = true) (G : MixedTreeCoefficients S)
      (_ : MixedClusterCalculus) (F : MixedFastChartLibrary S),
    ∃ B : MixedDampedLibrarySize G F,
      κ (mixedRoomData S) * min G.amplitude F.amplitude ≤ B.amplitude ∧
      κ (mixedRoomData S) * min G.inputRadius F.stateRadius ≤ B.inputRadius ∧
      κ (mixedRoomData S) * min G.parameterRadius F.parameterRadius ≤ B.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
        B.Compatible C → Nonempty (RetestablePrimitiveLibrary (.mixed S C))
