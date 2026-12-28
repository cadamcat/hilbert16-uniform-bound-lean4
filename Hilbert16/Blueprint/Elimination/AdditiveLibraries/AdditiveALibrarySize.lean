import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `AdditiveALibrarySize`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Numerical input bounds for the damped additive library. Every bound
is chosen from the actual original field and actual canonical coefficient
rooms before a kernel, flag test, word or derivative request is supplied.
Source: `06-additive.tex:11–15,28–61,129–170,1588–1748`. -/
structure AdditiveALibrarySize {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) where
  threshold : ℝ
  threshold_large : max 1 L.geometry.threshold < threshold
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_small : amplitude < 1 / 4
  profile_room : 16 * amplitude <
    min S.profileRadius (min L.profileRadius (min A.formal.profileRadius P.profileRadius))
  state_room : 16 * amplitude < min S.stateRadius (min L.stateRadius A.formal.fiberRadius)
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameter_room : 16 * parameterRadius <
    min S.parameterRadius (min A.formal.parameterRadius P.parameterRadius)
