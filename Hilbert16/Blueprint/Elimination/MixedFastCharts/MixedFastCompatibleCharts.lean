import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.FastCharts

/-!
# `mixed_fast_compatible_charts`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Construct the actual fast-damping graph and input contractions in the
opposite one-sided charge rings. Keep detuning scalar through the remaining
diagonal inversions, fix the balanced reciprocal normalization on the joint
ring, and retain the exact joint inverse and every smaller-quotient identity.
Coefficientwise compensation of the state derivative preserves a fixed
state disk; only meromorphic endpoint/fiber operations incur pole losses.
The chart rooms are explicit: they are bounded below by one positive
function of the room data of the specification.
Source: `08-mixed.tex:54–64,770–927,1000–1070,1391–1423`. -/
theorem mixed_fast_compatible_charts : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, S.damped = true → ∃ F : MixedFastChartLibrary S,
      κ (mixedRoomData S) ≤ F.amplitude ∧ κ (mixedRoomData S) ≤ F.stateRadius ∧
        κ (mixedRoomData S) ≤ F.parameterRadius := @_root_.Hilbert16.Blueprint.Packages.mixed_fast_compatible_charts_proof
