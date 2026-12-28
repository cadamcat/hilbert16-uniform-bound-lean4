import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.DivergentGraphSuppliers
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Atomic residuals under reassociation of graph coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.TerminalRecords
open scoped Topology

variable {d e calls : ℕ} {P : Fin calls → PrimitiveCall d}

/-- Coordinate renaming preserves the four kinds of terminal atoms. -/
def mapAtom (ι : Fin d ↪ Fin e) : TerminalAtom P →
    TerminalAtom (fun j => renameCall (P j) ι)
  | .coordinate j => .coordinate (ι j)
  | .primitive j word => .primitive j word
  | .affineExponential c a => .affineExponential c (extendCoeff ι a)
  | .ordinaryAnalytic arity op slot => .ordinaryAnalytic arity op (fun j => ι (slot j))

theorem mapAtom_expression (ι : Fin d ↪ Fin e) (atom : TerminalAtom P) :
    (mapAtom ι atom).expression = renameExpression ι atom.expression := by
  cases atom <;> rfl

theorem mapAtom_eval (ι : Fin d ↪ Fin e) (atom : TerminalAtom P) (z : Space e) :
    (mapAtom ι atom).eval z = atom.eval (fun j => z (ι j)) := by
  exact (congrArg (fun x => x.eval z) (mapAtom_expression ι atom)).trans
    (renameExpression_eval ι atom.expression z)

theorem mapAtom_regular (ι : Fin d ↪ Fin e) (atom : TerminalAtom P) (z : Space e) :
    (mapAtom ι atom).RegularAt z ↔ atom.RegularAt (fun j => z (ι j)) := by
  change (mapAtom ι atom).expression.RegularAt z ↔ atom.expression.RegularAt _
  rw [mapAtom_expression, renameExpression_regular]

/-- Polynomial evaluation needs only regularity of its actual finite atoms. -/
theorem polynomial_regular {s : ℕ} (atom : Fin s → TerminalAtom P)
    (p : RealPacketPolynomial s) (z : Space d) (h : ∀ i, (atom i).RegularAt z) :
    (p.terminal atom).RegularAt z := by
  induction p with
  | constant _ => trivial
  | input i => exact h i
  | add _ _ hp hq => exact ⟨hp, hq⟩
  | mul _ _ hp hq => exact ⟨hp, hq⟩

end Hilbert16.RawPackets.TerminalAtomicAssembly
