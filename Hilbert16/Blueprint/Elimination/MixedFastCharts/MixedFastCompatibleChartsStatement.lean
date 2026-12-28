import Mathlib.Util.TermReduce
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels

/-!
# The statement of `mixed_fast_compatible_charts`

The type of one declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.mixed_fast_compatible_charts`. -/
def mixed_fast_compatible_charts_wiredStatement : Prop :=
  ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, S.damped = true → ∃ F : MixedFastChartLibrary S,
      κ (mixedRoomData S) ≤ F.amplitude ∧ κ (mixedRoomData S) ≤ F.stateRadius ∧
        κ (mixedRoomData S) ≤ F.parameterRadius
