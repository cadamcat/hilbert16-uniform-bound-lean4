import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Stable independent chambers under eventual argument equality -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A stable call retains its ordinary ball and strict affine chamber
after eventual identification of its arguments. Its clock regime is a
limit condition, so no all-point auxiliary identity is required.
Source: 10-terminal.tex:973–1029; 11-counting.tex:838–871. -/
def stableResidualRoomOfEventuallyEq {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (z z' : ℕ → Space Q.call.argumentCount) (heq : z =ᶠ[atTop] z')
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
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    refine ⟨ε, hε, ?_⟩
    filter_upwards [heq, hmargin] with n hn hm
    change room.lower i + ε ≤ ∑ j, room.coefficient i j * Q.primitive.model.clock j (z' n)
    change room.lower i + ε ≤ ∑ j, room.coefficient i j * Q.primitive.model.clock j (z n) at hm
    rwa [← hn]
  regime := by
    change Tendsto (fun n => Q.primitive.model.clock 0 (z' n)) atTop atTop
    have hreg : Tendsto (fun n => Q.primitive.model.clock 0 (z n)) atTop atTop := room.regime
    exact hreg.congr' (heq.mono fun _ h => congrArg (Q.primitive.model.clock 0) h)

end Hilbert16.RawPackets
