import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Flattened coordinates of a finite graph extension -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

def terminalFlattenCoordinates (a d r : ℕ) : Space (a + (d + r)) →L[ℝ] Space ((a + d) + r) :=
  terminalAppendCLM (terminalExtensionOldProjection a d r) (terminalExtensionNewProjection a d r)

@[simp] theorem terminalFlattenCoordinates_append {a d r : ℕ} (x : Space a) (y : Space d) (z : Space r) :
    terminalFlattenCoordinates a d r (Fin.append x (Fin.append y z)) = Fin.append (Fin.append x y) z := by
  simp [terminalFlattenCoordinates]

def terminalFlattenEmbedding (a d r : ℕ) : Fin ((a + d) + r) ↪ Fin (a + (d + r)) where
  toFun := Fin.cast (Nat.add_assoc a d r)
  inj' := fun _ _ h => Fin.ext (congrArg (fun k : Fin (a + (d + r)) => k.val) h)

theorem terminalFlattenCoordinates_eq_embedding {a d r : ℕ} (z : Space (a + (d + r))) :
    terminalFlattenCoordinates a d r z = fun j => z (terminalFlattenEmbedding a d r j) := by
  let x := firstBlockCLM a (d + r) z
  let y := firstBlockCLM d r (lastBlockCLM a (d + r) z)
  let t := lastBlockCLM d r (lastBlockCLM a (d + r) z)
  have hz : Fin.append x (Fin.append y t) = z := by
    simp [x, y, t]
  rw [← hz, terminalFlattenCoordinates_append]
  exact Fin.append_assoc x y t

def terminalFlattenExpression {a d r calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + r)))
    (e : CallFreeTerminalExpression ((a + d) + r)) : TerminalExpression P :=
  liftCallFreeTerminal P (terminalFlattenEmbedding a d r) e

theorem terminalFlattenExpression_eval {a d r calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + r)))
    (e : CallFreeTerminalExpression ((a + d) + r)) (z : Space (a + (d + r))) :
    (terminalFlattenExpression P e).eval z = e.eval (terminalFlattenCoordinates a d r z) := by
  rw [terminalFlattenExpression, liftCallFreeTerminal_eval, terminalFlattenCoordinates_eq_embedding]

theorem terminalFlattenExpression_regular {a d r calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + r)))
    (e : CallFreeTerminalExpression ((a + d) + r)) (z : Space (a + (d + r))) :
    (terminalFlattenExpression P e).RegularAt z ↔ e.RegularAt (terminalFlattenCoordinates a d r z) := by
  rw [terminalFlattenExpression, liftCallFreeTerminal_regular, terminalFlattenCoordinates_eq_embedding]

end Hilbert16.RawPackets
