import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `LayerLibrarySize`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

/-- Uniform numerical room for the actual layer field and its fixed-side
canonical formal coefficients. A kernel certificate is supplied only after
these bounds have been chosen.
Source: `07-regular.tex:3–8,68–136,184–303,574–639`. -/
structure LayerLibrarySize {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) where
  threshold : ℝ
  threshold_large : 1 < threshold
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_room : 16 * amplitude < min S.profileRadius (min R.fastRadius N.fastRadius)
  inputRadius : ℝ
  input_positive : 0 < inputRadius
  input_room : 16 * inputRadius < min S.base.stateRadius (min R.stateRadius N.stateRadius)
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_room : 16 * parameterRadius <
    min S.base.parameterRadius (min R.parameterRadius N.parameterRadius)
