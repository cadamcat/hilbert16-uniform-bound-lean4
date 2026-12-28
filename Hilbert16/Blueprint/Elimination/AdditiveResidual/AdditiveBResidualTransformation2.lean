import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.AdditiveB.Residual
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additive_b_residual_transformation`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidual`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Construct actual imbalanced residual coefficients and balanced drift
from the original analytic additive field. The finite defining recursions
retain the exact integer charge and rational power diagonals and zero-data
vertices. All fixed-side tails converge on common positive fast/state rooms,
with separate row/column majorants and regular small pure-side maps.
The profile, fast, state and ordinary rooms are fixed fractions of the
model's boxes, with a constant depending only on the room data; the threshold
may depend on the model. The polygon constants are fixed geometric constants
chosen before the amplitudes, so the lateral aperture `tilt` is bounded below
by the same room-data constant.
Source: `06-additive.tex:11–15,193–205,247–281,365–415,410–430`;
`10-terminal.tex:76–80`. -/
theorem additive_b_residual_transformation :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveBSpec,
      ∃ T : AdditiveBResidualTransformation S,
        κ (additiveBRoomData S) * min 1 S.profileRadius ≤ T.profileRadius ∧
        κ (additiveBRoomData S) * S.profileRadius ≤ T.fastRadius ∧
        κ (additiveBRoomData S) * S.stateRadius ≤ T.stateRadius ∧
        κ (additiveBRoomData S) * S.parameterRadius ≤ T.parameterRadius ∧
        κ (additiveBRoomData S) ≤ T.geometry.tilt := @_root_.Hilbert16.Blueprint.Packages.additive_b_residual_transformation_proof
