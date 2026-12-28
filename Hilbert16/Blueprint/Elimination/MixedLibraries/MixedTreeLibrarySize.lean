import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedTreeLibrarySize`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

structure MixedTreeLibrarySize {S : MixedSpec} (G : MixedTreeCoefficients S)
    extends MixedLibraryBounds S where
  tree_amplitude : 16 * amplitude < G.amplitude
  tree_input : 16 * inputRadius < G.inputRadius
  tree_parameter : 16 * parameterRadius < G.parameterRadius
