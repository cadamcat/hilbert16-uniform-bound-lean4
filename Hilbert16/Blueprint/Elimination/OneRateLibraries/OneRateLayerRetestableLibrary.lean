import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Library

/-!
# `one_rate_layer_retestable_library`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- Construct the actual one-rate layer packets from the original field,
its actual base-flow rectification and its unique imbalance normalization.
Finite charge extraction uses the regular input inverse, positive-charge
drift integrals over the fixed slow interval, and the original endpoint
base-flow operation. Charge `k` has outside clock degree at most `k`.
Optimal slow truncation is retired at the first index of the inverse
leading clock. The actual old-leaf finite Taylor diagrams, independently
formed ambient jets, controlled-family uniformity and safety of every
admissible column are retained. Numerical bounds precede every kernel
certificate and every finite request.
Source: `07-regular.tex:82–136,148–183,334–429,433–679`. -/
theorem one_rate_layer_retestable_library {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) :
    ∃ B : LayerLibrarySize N, ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S),
      B.Compatible C → Nonempty (EveryColumnPrimitiveLibrary (.layer S C)) := _root_.Hilbert16.Blueprint.Packages.one_rate_layer_retestable_library_proof ..
