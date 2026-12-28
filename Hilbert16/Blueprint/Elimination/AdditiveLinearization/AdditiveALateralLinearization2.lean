import Hilbert16.AdditiveA.Lateral
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additive_a_lateral_linearization`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Construct the actual lateral graph and convergent analytic fiber change
for the given bounded analytic additive field. The graph and the fiber
coefficients retain their opposite zero-data vertices; the exact nonlinear
field and its state derivative determine the linearized equation. All
threshold, profile, state and ordinary room choices precede coefficient and
derivative orders, and the inverse covers an actual state input disk.
The profile, state and ordinary rooms are fixed fractions of the model's
boxes, with a constant depending only on the room data (amplitudes smaller
than a fixed constant determined by the boxes); the threshold may depend on
the model. The polygon constants are fixed geometric constants chosen before
the amplitudes, so the lateral aperture `tilt` is bounded below by the same
room-data constant.
Source: `06-additive.tex:11–15,191–245,285–294,351–364,410–430`;
`10-terminal.tex:76–80`. -/
theorem additive_a_lateral_linearization :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveASpec,
      ∃ L : AdditiveALateralLinearization S,
        κ (additiveARoomData S) * min 1 S.profileRadius ≤ L.profileRadius ∧
        κ (additiveARoomData S) * S.stateRadius ≤ L.stateRadius ∧
        κ (additiveARoomData S) * S.parameterRadius ≤ L.parameterRadius ∧
        κ (additiveARoomData S) ≤ L.geometry.tilt := @_root_.Hilbert16.Blueprint.Packages.additive_a_lateral_linearization_proof
