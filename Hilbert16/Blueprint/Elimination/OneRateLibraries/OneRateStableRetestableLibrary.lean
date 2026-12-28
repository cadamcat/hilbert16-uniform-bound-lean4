import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.StableLibrary

/-!
# `one_rate_stable_retestable_library`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- Construct the stable packets from the original forcing and the unique
slow graph/fiber normalization. The actual endpoint is compared with the
regular inverse at slow time zero, bounded slope integration, independent
endpoint damping and the same fiber change at slow time one. Its charge
coefficients have no outside positive clock power. Retire the numerical
optimal order at the prescribed inverse-clock index, and identify the
actual extracted germs under retests by their finite Taylor descent.
One common numerical room precedes all kernel and derivative requests; the
input room is an explicit fraction of the state and fiber rooms, fixed by the
stable room data. Every column in each controlled finite-request response is
safe.
Source: `07-regular.tex:138–183,334–350,398–429,433–679`. -/
theorem one_rate_stable_retestable_library : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : StableSpec} (N : StableFormalNormalization S), ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * min S.stateRadius N.fiberRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → Nonempty (EveryColumnPrimitiveLibrary (.stable S C)) := @_root_.Hilbert16.Blueprint.Packages.one_rate_stable_retestable_library_proof
