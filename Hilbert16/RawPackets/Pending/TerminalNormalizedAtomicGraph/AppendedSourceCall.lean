import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Source calls on newly appended independent argument coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords

def terminalExtensionNewEmbedding (a d b : ℕ) : Fin b ↪ Fin (a + (d + b)) :=
  (Fin.natAddEmb (a + d)).trans (terminalFlattenEmbedding a d b)

theorem terminalExtensionNewEmbedding_projection {a d b : ℕ} (z : Space (a + (d + b))) :
    (fun j => z (terminalExtensionNewEmbedding a d b j)) = terminalExtensionNewProjection a d b z := by
  have h := congrArg (lastBlockCLM (a + d) b) (terminalFlattenCoordinates_eq_embedding z)
  exact h.symm.trans (terminalFlattenCoordinates_last z)

def terminalNewArgumentCall {a d b : ℕ} (source : PrimitiveCall b) : PrimitiveCall (a + (d + b)) :=
  renameCall source (terminalExtensionNewEmbedding a d b)

theorem terminalNewArgumentCall_arguments {a d b : ℕ} (source : PrimitiveCall b)
    (z : Space (a + (d + b))) :
    (terminalNewArgumentCall (a := a) (d := d) source).arguments z =
      source.arguments (terminalExtensionNewProjection a d b z) := by
  change source.arguments (fun j => z (terminalExtensionNewEmbedding a d b j)) = _
  rw [terminalExtensionNewEmbedding_projection]

def terminalAppendedCallFamily {a d b calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))
    (source : PrimitiveCall b) : Fin (calls + 1) → PrimitiveCall (a + (d + b)) :=
  Fin.append (fun j => terminalExtendCall b (P j)) (fun _ : Fin 1 => terminalNewArgumentCall source)

theorem terminalAppendedCallFamily_old {a d b calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))
    (source : PrimitiveCall b) (j : Fin calls) :
    terminalAppendedCallFamily P source (j.castAdd 1) = terminalExtendCall b (P j) :=
  Fin.append_left _ _ j

theorem terminalAppendedCallFamily_new {a d b calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))
    (source : PrimitiveCall b) (j : Fin 1) :
    terminalAppendedCallFamily P source (j.natAdd calls) = terminalNewArgumentCall source :=
  Fin.append_right _ _ j

def terminalAppendedCallExpression {a d b calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (source : PrimitiveCall b) (e : TerminalExpression (fun j => terminalExtendCall b (P j))) :
    TerminalExpression (terminalAppendedCallFamily P source) :=
  transportCalls (Fin.castAdd 1) (terminalAppendedCallFamily_old P source) e

theorem terminalAppendedCallExpression_eval {a d b calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (source : PrimitiveCall b) (e : TerminalExpression (fun j => terminalExtendCall b (P j)))
    (z : Space (a + (d + b))) : (terminalAppendedCallExpression source e).eval z = e.eval z :=
  transportCalls_eval _ _ _ _

theorem terminalAppendedCallExpression_regular {a d b calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (source : PrimitiveCall b) (e : TerminalExpression (fun j => terminalExtendCall b (P j)))
    (z : Space (a + (d + b))) : (terminalAppendedCallExpression source e).RegularAt z ↔ e.RegularAt z :=
  transportCalls_regular _ _ _ _

def terminalAppendedSourceValue {a d b calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))
    (source : PrimitiveCall b) : TerminalExpression (terminalAppendedCallFamily P source) :=
  .primitive ((0 : Fin 1).natAdd calls) []

theorem terminalAppendedSourceValue_eval {a d b calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))
    (source : PrimitiveCall b) (z : Space (a + (d + b))) :
    (terminalAppendedSourceValue P source).eval z =
      source.primitive.kernel.transfer (source.arguments (terminalExtensionNewProjection a d b z)) := by
  change independentJet [] _ ((terminalAppendedCallFamily P source _).arguments z) = _
  rw [terminalAppendedCallFamily_new, terminalNewArgumentCall_arguments]
  rfl

theorem terminalAppendedSourceValue_regular {a d b calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))
    (source : PrimitiveCall b) (z : Space (a + (d + b))) :
    (terminalAppendedSourceValue P source).RegularAt z ↔
      source.arguments (terminalExtensionNewProjection a d b z) ∈ source.primitive.kernel.domain := by
  change (terminalAppendedCallFamily P source _).arguments z ∈ _ ↔ _
  rw [terminalAppendedCallFamily_new, terminalNewArgumentCall_arguments]
  rfl

end Hilbert16.RawPackets
