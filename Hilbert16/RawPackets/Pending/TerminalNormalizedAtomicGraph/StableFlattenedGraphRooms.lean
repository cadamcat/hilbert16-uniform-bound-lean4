import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The same independent stable chamber on flattened graph coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Coordinate reassociation preserves the actual primitive library,
ordinary ball, affine chamber and all its positive sequence margins.
No graph ties are added to the independent admission test.
Source: 10-terminal.tex:973–1029; 11-counting.tex:838–871. -/
def stableResidualFlattenedGraphRoom {a d : ℕ} {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (z : ℕ → Space (a + (d + ((S.ordinaryDimension + 1) + 1 + 1))))
    (y : ℕ → Space ((S.ordinaryDimension + 1) + 1 + 1))
    (room : LargeTerminalCallRoom Q.call y)
    (harg : ∀ n, (terminalFlattenCall (stableResidualGraphCall (a := a + d) Q)).arguments (z n) = y n) :
    LargeTerminalCallRoom (terminalFlattenCall (stableResidualGraphCall (a := a + d) Q)) z := by
  let P := terminalFlattenCall (stableResidualGraphCall (a := a + d) Q)
  have hord (n : ℕ) : P.primitive.model.withoutClocks (P.arguments (z n)) =
      Q.call.primitive.model.withoutClocks (Q.call.arguments (y n)) :=
    congrArg Q.primitive.model.withoutClocks (harg n)
  have hclock (n : ℕ) (j : Fin 2) : P.primitive.model.clock j (P.arguments (z n)) =
      Q.call.primitive.model.clock j (Q.call.arguments (y n)) :=
    congrArg (Q.primitive.model.clock j) (harg n)
  refine {
    ordinaryLimit := room.ordinaryLimit
    radius := room.radius
    radius_positive := room.radius_positive
    ordinary_converges := room.ordinary_converges.congr' (Eventually.of_forall fun n => (hord n).symm)
    constraintCount := room.constraintCount
    coefficient := room.coefficient
    lower := room.lower
    admitted := room.admitted
    margin := ?_
    regime := ?_ }
  · intro i
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hmargin] with n hn
    have hsum : (∑ j, room.coefficient i j * P.primitive.model.clock j (P.arguments (z n))) =
        ∑ j, room.coefficient i j * Q.call.primitive.model.clock j (Q.call.arguments (y n)) :=
      Finset.sum_congr rfl fun j _ => congrArg (fun t => room.coefficient i j * t) (hclock n j)
    rw [hsum]
    exact hn
  · have hreg : Tendsto (fun n => Q.call.primitive.model.clock 0 (Q.call.arguments (y n))) atTop atTop := room.regime
    change Tendsto (fun n => P.primitive.model.clock 0 (P.arguments (z n))) atTop atTop
    exact hreg.congr' (Eventually.of_forall fun n => (hclock n 0).symm)

end Hilbert16.RawPackets
