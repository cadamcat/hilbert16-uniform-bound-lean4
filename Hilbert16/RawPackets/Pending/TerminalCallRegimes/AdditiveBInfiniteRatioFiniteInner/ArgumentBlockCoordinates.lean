import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
/-! # Independent copied argument blocks in a single enlarged graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint Hilbert16.Graphs

def argumentBlockSlot (a d r : ℕ) : Fin r ↪ Fin (a + (d + r)) :=
  (Fin.natAddEmb (a + d)).trans (terminalFlattenEmbedding a d r)

theorem argumentBlockSlot_projection {a d r : ℕ} (z : Space (a + (d + r))) :
    (fun j => z (argumentBlockSlot a d r j)) = terminalExtensionNewProjection a d r z := by
  ext j
  have h := congrFun (terminalFlattenCoordinates_eq_embedding z) (j.natAdd (a + d))
  exact h.symm.trans (congrFun (terminalFlattenCoordinates_last z) j)

def argumentBlockCall {r : ℕ} (a d : ℕ) (p : AdmittedPrimitive r) : PrimitiveCall (a + (d + r)) where
  argumentCount := r
  primitive := p
  slot := argumentBlockSlot a d r

theorem argumentBlockCall_arguments {r : ℕ} (a d : ℕ) (p : AdmittedPrimitive r)
    (z : Space (a + (d + r))) :
    (argumentBlockCall a d p).arguments z = terminalExtensionNewProjection a d r z :=
  argumentBlockSlot_projection z

theorem extensionOldProjection_append {a d r : ℕ} (x : Space a) (y : Space d) (z : Space r) :
    terminalExtensionOldProjection a d r (Fin.append x (Fin.append y z)) = Fin.append x y := by
  simp [terminalExtensionOldProjection]

theorem extensionNewProjection_append {a d r : ℕ} (x : Space a) (y : Space d) (z : Space r) :
    terminalExtensionNewProjection a d r (Fin.append x (Fin.append y z)) = z := by
  simp [terminalExtensionNewProjection]

theorem argumentBlockCall_append {r : ℕ} (a d : ℕ) (p : AdmittedPrimitive r)
    (x : Space a) (y : Space d) (z : Space r) :
    (argumentBlockCall a d p).arguments (Fin.append x (Fin.append y z)) = z := by
  rw [argumentBlockCall_arguments, extensionNewProjection_append]

end Hilbert16.RawPackets.AdditiveBActionNormalization
