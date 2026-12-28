import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates

/-!
# The statement of `mixed_undamped_retestable_library`

The type of one declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.mixed_undamped_retestable_library`. -/
def mixed_undamped_retestable_library_wiredStatement : Prop :=
  ∀ {S : MixedSpec} (h : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus),
    ∃ B : MixedTreeLibrarySize G, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → Nonempty (RetestablePrimitiveLibrary (.mixed S C))
