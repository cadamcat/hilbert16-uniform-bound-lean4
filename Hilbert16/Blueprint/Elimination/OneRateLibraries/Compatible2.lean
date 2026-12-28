import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `StableLibrarySize.Compatible`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

def StableLibrarySize.Compatible {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {a : ℕ} {K : ScalarKernel a}
    (C : StableCertificate K S) : Prop :=
  B.threshold ≤ C.threshold ∧ C.amplitude ≤ B.inputRadius ∧
    C.parameterSlack ≤ B.parameterRadius
