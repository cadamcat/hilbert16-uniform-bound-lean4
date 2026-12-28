import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `AdditiveBLibrarySize`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The residual library additionally reserves an independent state room
and fixed fast-radius slack inside the actual fixed-side transformations.
Source: `06-additive.tex:62–98,129–170,365–415,1588–1748`. -/
structure AdditiveBLibrarySize {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) where
  threshold : ℝ
  threshold_large : max 1 T.geometry.threshold < threshold
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_small : amplitude < 1 / 4
  profile_room : 16 * amplitude < min T.profileRadius
    (min T.fastRadius (min A.formal.profileRadius (min A.formal.fastRadius P.profileRadius)))
  inputRadius : ℝ
  inputRadius_positive : 0 < inputRadius
  input_room : 16 * inputRadius < min S.stateRadius
    (min T.stateRadius (min A.formal.ordinaryRadius P.ordinaryRadius))
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameter_room : 16 * parameterRadius < min S.parameterRadius
    (min T.parameterRadius (min A.formal.ordinaryRadius P.ordinaryRadius))
