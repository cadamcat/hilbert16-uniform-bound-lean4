import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `LayerLibrarySize.Compatible`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

def LayerLibrarySize.Compatible {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S) : Prop :=
  B.threshold ≤ C.threshold ∧ C.amplitude ≤ B.amplitude ∧
    C.inputRadius ≤ B.inputRadius ∧ C.parameterSlack ≤ B.parameterRadius
