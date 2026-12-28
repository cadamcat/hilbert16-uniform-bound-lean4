import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedLibraryBounds.Compatible`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

/-- These comparisons concern only numerical rooms. The theorem supplying
a library separately retains its actual field and rate specification. -/
def MixedLibraryBounds.Compatible {S : MixedSpec} (B : MixedLibraryBounds S)
    {a : ℕ} {K : ScalarKernel a} {S' : MixedSpec} (C : MixedCertificate K S') : Prop :=
  C.amplitude ≤ B.amplitude ∧ C.inputRadius ≤ B.inputRadius ∧ C.parameterSlack ≤ B.parameterRadius
