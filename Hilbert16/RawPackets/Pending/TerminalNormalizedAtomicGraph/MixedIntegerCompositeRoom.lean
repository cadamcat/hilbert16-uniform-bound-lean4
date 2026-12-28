import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
/-! # The same independent source chamber for the composed mixed arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Replacing the old source arguments by eventually equal composed
arguments keeps the SAME independent ball, clock chamber and margins.
The integer source has a one-rate regime, so its regime is a limit condition.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def mixedIntegerRoomOfEventuallyEq {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} {R : MixedBoundedWFieldRoom S v ξ}
    {N : MixedChargeNormalization S} (Q : MixedIntegerSource R N)
    (z z' : ℕ → LayerPoint (R.integerSpec N)) (heq : z =ᶠ[atTop] z')
    (room : LargeTerminalCallRoom Q.call z) : LargeTerminalCallRoom Q.call z' where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.congr'
    (heq.mono fun _ h => congrArg Q.primitive.model.withoutClocks h)
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε,hε,hmargin⟩ := room.margin i
    refine ⟨ε,hε,?_⟩
    filter_upwards [heq,hmargin] with n hn hm
    change room.lower i + ε ≤ ∑ j, room.coefficient i j * Q.primitive.model.clock j (z' n)
    change room.lower i + ε ≤ ∑ j, room.coefficient i j * Q.primitive.model.clock j (z n) at hm
    rwa [← hn]
  regime := by
    change Tendsto (fun n => Q.primitive.model.clock 0 (z' n)) atTop atTop
    have hreg : Tendsto (fun n => Q.primitive.model.clock 0 (z n)) atTop atTop := room.regime
    exact hreg.congr' (heq.mono fun _ h => congrArg (Q.primitive.model.clock 0) h)

end Hilbert16.RawPackets
