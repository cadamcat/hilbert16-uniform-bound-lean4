import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `StableLibrarySize`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

/-- The stable kernel uses the actual forcing field, a small independent
input, and a fixed parameter box inside the common graph/fiber room.
Source: `07-regular.tex:41–45,138–146,205–219,305–332`. -/
structure StableLibrarySize {S : StableSpec} (N : StableFormalNormalization S) where
  threshold : ℝ
  threshold_large : 1 < threshold
  inputRadius : ℝ
  input_positive : 0 < inputRadius
  input_room : 16 * inputRadius < min S.stateRadius N.fiberRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_room : 16 * parameterRadius < min S.parameterRadius N.parameterRadius
