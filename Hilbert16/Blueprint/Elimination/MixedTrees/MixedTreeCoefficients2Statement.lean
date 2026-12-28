import Mathlib.Util.TermReduce
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels

/-!
# The statement of `mixed_tree_coefficients`

The type of one declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.mixed_tree_coefficients`. -/
def mixed_tree_coefficients_wiredStatement : Prop :=
  ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, ∃ G : MixedTreeCoefficients S,
      κ (mixedRoomData S) ≤ G.amplitude ∧ κ (mixedRoomData S) ≤ G.inputRadius ∧
        κ (mixedRoomData S) ≤ G.parameterRadius
