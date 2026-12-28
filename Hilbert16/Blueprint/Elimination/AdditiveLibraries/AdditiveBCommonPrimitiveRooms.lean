import Hilbert16.AdditiveB.CommonRooms
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `additive_b_common_primitive_rooms`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination

/-- Reserve common slow/state rooms for all fixed-side residual coefficients
and finite balanced-drift words. Ordinary state derivatives precede all
substitutions, and the primitive constants use the same actual infinity
normalization. No joint mixed fast-series convergence is asserted.
The common rooms are fixed fractions of the formal rooms, with a constant
depending only on the room data.
Source: `06-additive.tex:11–15,365–415,735–741,755–811,978–1063`. -/
theorem additive_b_common_primitive_rooms :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      {T : AdditiveBResidualTransformation S} (A : AdditiveBSlowCoefficientLibrary T),
      ∃ P : AdditiveBCommonPrimitives A,
        κ (additiveBRoomData S) * A.formal.profileRadius ≤ P.profileRadius ∧
        κ (additiveBRoomData S) * A.formal.ordinaryRadius ≤ P.ordinaryRadius := @_root_.Hilbert16.Blueprint.Packages.additive_b_common_primitive_rooms_proof
