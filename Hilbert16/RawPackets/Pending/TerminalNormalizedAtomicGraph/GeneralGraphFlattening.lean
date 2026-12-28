import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Flattening actual primitive calls and their finite expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalRecords

def terminalFlattenCall {a d r : ℕ} (P : PrimitiveCall ((a + d) + r)) : PrimitiveCall (a + (d + r)) :=
  renameCall P (terminalFlattenEmbedding a d r)

theorem terminalFlattenCall_arguments {a d r : ℕ} (P : PrimitiveCall ((a + d) + r))
    (z : Space (a + (d + r))) :
    (terminalFlattenCall P).arguments z = P.arguments (terminalFlattenCoordinates a d r z) := by
  rw [terminalFlattenCoordinates_eq_embedding]
  rfl

def terminalFlattenGeneralExpression {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (e : TerminalExpression P) : TerminalExpression (fun j => terminalFlattenCall (P j)) :=
  renameExpression (terminalFlattenEmbedding a d r) e

theorem terminalFlattenGeneralExpression_eval {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (e : TerminalExpression P) (z : Space (a + (d + r))) :
    (terminalFlattenGeneralExpression e).eval z = e.eval (terminalFlattenCoordinates a d r z) := by
  change (renameExpression (terminalFlattenEmbedding a d r) e).eval z = _
  rw [renameExpression_eval, terminalFlattenCoordinates_eq_embedding]

theorem terminalFlattenGeneralExpression_regular {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (e : TerminalExpression P) (z : Space (a + (d + r))) :
    (terminalFlattenGeneralExpression e).RegularAt z ↔ e.RegularAt (terminalFlattenCoordinates a d r z) := by
  change (renameExpression (terminalFlattenEmbedding a d r) e).RegularAt z ↔ _
  rw [renameExpression_regular, terminalFlattenCoordinates_eq_embedding]

end Hilbert16.RawPackets
