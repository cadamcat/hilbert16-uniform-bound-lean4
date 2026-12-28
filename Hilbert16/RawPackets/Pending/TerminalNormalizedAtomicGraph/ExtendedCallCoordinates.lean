import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Actual call coordinates after adjoining graph states -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalRecords Hilbert16.Graphs

def terminalExtensionOldEmbedding (a d r : ℕ) : Fin (a + d) ↪ Fin (a + (d + r)) :=
  (Fin.castAddEmb r).trans (terminalFlattenEmbedding a d r)

theorem terminalExtensionOldEmbedding_projection {a d r : ℕ} (z : Space (a + (d + r))) :
    (fun j => z (terminalExtensionOldEmbedding a d r j)) = terminalExtensionOldProjection a d r z := by
  have h := congrArg (firstBlockCLM (a + d) r) (terminalFlattenCoordinates_eq_embedding z)
  exact h.symm.trans (terminalFlattenCoordinates_first z)

def terminalExtendCall {a d : ℕ} (r : ℕ) (P : PrimitiveCall (a + d)) : PrimitiveCall (a + (d + r)) :=
  renameCall P (terminalExtensionOldEmbedding a d r)

def terminalExtendExpression {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (r : ℕ) (e : TerminalExpression P) : TerminalExpression (fun j => terminalExtendCall r (P j)) :=
  renameExpression (terminalExtensionOldEmbedding a d r) e

theorem terminalExtendCall_arguments {a d : ℕ} (r : ℕ) (P : PrimitiveCall (a + d))
    (z : Space (a + (d + r))) :
    (terminalExtendCall r P).arguments z = P.arguments (terminalExtensionOldProjection a d r z) := by
  change P.arguments (fun j => z (terminalExtensionOldEmbedding a d r j)) = _
  rw [terminalExtensionOldEmbedding_projection]

theorem terminalExtendExpression_eval {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (r : ℕ) (e : TerminalExpression P) (z : Space (a + (d + r))) :
    (terminalExtendExpression r e).eval z = e.eval (terminalExtensionOldProjection a d r z) := by
  change (renameExpression _ e).eval z = _
  rw [renameExpression_eval, terminalExtensionOldEmbedding_projection]

theorem terminalExtendExpression_regular {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (r : ℕ) (e : TerminalExpression P) (z : Space (a + (d + r))) :
    (terminalExtendExpression r e).RegularAt z ↔ e.RegularAt (terminalExtensionOldProjection a d r z) := by
  change (renameExpression _ e).RegularAt z ↔ _
  rw [renameExpression_regular, terminalExtensionOldEmbedding_projection]

end Hilbert16.RawPackets
