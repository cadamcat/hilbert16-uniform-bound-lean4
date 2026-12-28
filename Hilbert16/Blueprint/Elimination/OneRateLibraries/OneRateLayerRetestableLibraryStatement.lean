import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels

/-!
# The statement of `one_rate_layer_retestable_library`

The type of one declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.one_rate_layer_retestable_library`. -/
def one_rate_layer_retestable_library_wiredStatement : Prop :=
  ∀ {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R),
    ∃ B : LayerLibrarySize N, ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S),
      B.Compatible C → Nonempty (EveryColumnPrimitiveLibrary (.layer S C))
