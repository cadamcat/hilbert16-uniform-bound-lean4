import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels

/-!
# The statement of `one_rate_stable_retestable_library`

The type of one declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.one_rate_stable_retestable_library`. -/
def one_rate_stable_retestable_library_wiredStatement : Prop :=
  ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : StableSpec} (N : StableFormalNormalization S), ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * min S.stateRadius N.fiberRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → Nonempty (EveryColumnPrimitiveLibrary (.stable S C))
