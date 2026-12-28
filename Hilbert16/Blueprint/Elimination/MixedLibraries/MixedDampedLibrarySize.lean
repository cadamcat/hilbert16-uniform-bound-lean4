import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedDampedLibrarySize`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

structure MixedDampedLibrarySize {S : MixedSpec} (G : MixedTreeCoefficients S)
    (F : MixedFastChartLibrary S) extends MixedTreeLibrarySize G where
  chart_amplitude : 16 * amplitude < F.amplitude
  chart_input : 16 * inputRadius < F.stateRadius
  chart_parameter : 16 * parameterRadius < F.parameterRadius
