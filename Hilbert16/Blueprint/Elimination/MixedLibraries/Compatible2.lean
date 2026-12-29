import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible

/-!
# `MixedTreeLibrarySize.Compatible`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

def MixedTreeLibrarySize.Compatible {S : MixedSpec} {G : MixedTreeCoefficients S}
    (B : MixedTreeLibrarySize G) {a : ℕ} {K : ScalarKernel a} {S' : MixedSpec}
    (C : MixedCertificate K S') : Prop := B.toMixedLibraryBounds.Compatible C
