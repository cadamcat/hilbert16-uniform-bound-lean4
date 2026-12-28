import Hilbert16.AdditiveA.CommonRooms
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `additive_a_common_primitive_rooms`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination

/-- Reserve common analytic input rooms for every finite graph/fiber word,
then perform the actual radial and canonical infinite-anchor normalizations.
The fixed rational resonance rule and exact integrable residuals determine
the ordinary germs; finite-to-infinite replacement remains power accurate.
The common rooms are fixed fractions of the formal rooms, with a constant
depending only on the room data.
Source: `06-additive.tex:11–15,755–811,813–826,978–1002,1023–1063`. -/
theorem additive_a_common_primitive_rooms :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveASpec}
      {L : AdditiveALateralLinearization S} (A : AdditiveASlowCoefficientLibrary L),
      ∃ P : AdditiveACommonPrimitives A,
        κ (additiveARoomData S) * A.formal.profileRadius ≤ P.profileRadius ∧
        κ (additiveARoomData S) * A.formal.parameterRadius ≤ P.parameterRadius := @_root_.Hilbert16.Blueprint.Packages.additive_a_common_primitive_rooms_proof
