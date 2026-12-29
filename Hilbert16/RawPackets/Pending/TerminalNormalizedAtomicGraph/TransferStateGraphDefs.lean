import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeExtensionDerivatives
/-! # Successive transfer states with finite equations and old jets -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

def terminalStateCoordinate {a d r calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + r)))
    (j : Fin r) : TerminalExpression P := .coordinate (terminalFlattenEmbedding a d r (j.natAdd (a + d)))

theorem terminalStateCoordinate_eval {a d r calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + r)))
    (j : Fin r) (z : Space (a + (d + r))) :
    (terminalStateCoordinate P j).eval z = terminalExtensionNewProjection a d r z j := by
  have h := congrFun (terminalFlattenCoordinates_eq_embedding z) (j.natAdd (a + d))
  exact h.symm.trans (congrFun (terminalFlattenCoordinates_last z) j)

end Hilbert16.RawPackets
