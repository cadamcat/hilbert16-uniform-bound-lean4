import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedDampedLibrarySize.Compatible`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

def MixedDampedLibrarySize.Compatible {S : MixedSpec} {G : MixedTreeCoefficients S}
    {F : MixedFastChartLibrary S} (B : MixedDampedLibrarySize G F)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) : Prop :=
  B.toMixedTreeLibrarySize.Compatible C
