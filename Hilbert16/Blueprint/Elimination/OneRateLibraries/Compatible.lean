import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize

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
