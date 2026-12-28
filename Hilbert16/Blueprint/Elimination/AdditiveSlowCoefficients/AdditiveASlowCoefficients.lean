import Hilbert16.AdditiveA.SlowCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additive_a_slow_coefficients`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Produce common analytic formal slow coefficients for the actual lateral
graph, fiber and original state-slope functions. Their weighted Gevrey errors
hold on fixed padded interiors, and neighboring anchors agree exponentially
down to the inner radius. Their exact radial restrictions and side-specific
canonical infinite jets feed the normalized primitive construction, with
threshold and room fixed before all derivative orders. The formal profile,
fiber and ordinary rooms are fixed fractions of the rooms of the given
linearization, with a constant depending only on the room data.
Source: `06-additive.tex:11–15,285–316,410–430,416–726`. -/
theorem additive_a_slow_coefficients :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveASpec}
      (L : AdditiveALateralLinearization S), ∃ A : AdditiveASlowCoefficientLibrary L,
        κ (additiveARoomData S) * L.profileRadius ≤ A.formal.profileRadius ∧
        κ (additiveARoomData S) * L.stateRadius ≤ A.formal.fiberRadius ∧
        κ (additiveARoomData S) * L.parameterRadius ≤ A.formal.parameterRadius := @_root_.Hilbert16.Blueprint.Packages.additive_a_slow_coefficients_proof
