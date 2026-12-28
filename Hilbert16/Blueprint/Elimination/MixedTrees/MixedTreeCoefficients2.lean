import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Trees

/-!
# `mixed_tree_coefficients`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Expand the actual mixed integral equation into its ordered planar
trees using the original independent field Taylor coefficients. One
designated fast profile per event gives common analytic input rooms,
factorial compensation and a geometric norm at every mass. Those rooms
precede every charge and derivative request, and the convergent real sum
is the original kernel output with its exact homogeneous free term.
The rooms are explicit: they are bounded below by one positive function of
the room data of the specification.
Source: `08-mixed.tex:54–64,209–343,363–382,1491–1508`. -/
theorem mixed_tree_coefficients : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, ∃ G : MixedTreeCoefficients S,
      κ (mixedRoomData S) ≤ G.amplitude ∧ κ (mixedRoomData S) ≤ G.inputRadius ∧
        κ (mixedRoomData S) ≤ G.parameterRadius := @_root_.Hilbert16.Blueprint.Packages.mixed_tree_coefficients_proof
