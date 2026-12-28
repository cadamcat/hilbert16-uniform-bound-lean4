import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Finite equations on one extended regular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

@[simp] theorem terminalFlattenCoordinates_first {a d r : ℕ} (z : Space (a + (d + r))) :
    firstBlockCLM (a + d) r (terminalFlattenCoordinates a d r z) = terminalExtensionOldProjection a d r z := by
  simp [terminalFlattenCoordinates]

@[simp] theorem terminalFlattenCoordinates_last {a d r : ℕ} (z : Space (a + (d + r))) :
    lastBlockCLM (a + d) r (terminalFlattenCoordinates a d r z) = terminalExtensionNewProjection a d r z := by
  simp [terminalFlattenCoordinates]

def terminalExtensionEquationExpressions {a d r : ℕ}
    (E : Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) :
    Fin (d + r) → CallFreeTerminalExpression (a + (d + r)) :=
  Fin.append
    (fun j => terminalFlattenExpression Fin.elim0 (liftCallFreeTerminal Fin.elim0 (Fin.castAddEmb r) (E j)))
    (fun j => terminalFlattenExpression Fin.elim0 (terminalExplicitGraphExpression Fin.elim0 f j))

/-- The original equations and the explicit extension equations form
one finite terminal system on the enlarged independent ambient domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalExtensionEquationExpressions_finite {a d r : ℕ} (G : RegularGraph a d)
    (E : Fin d → CallFreeTerminalExpression (a + d))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (hf : ∀ z ∈ G.ambient, ∀ j, (f j).RegularAt z)
    (z : Space (a + (d + r))) (hz : z ∈ (terminalRegularGraphExtension G f hf).ambient) :
    ∀ j, (terminalExtensionEquationExpressions E f j).RegularAt z ∧
      (terminalExtensionEquationExpressions E f j).eval z = (terminalRegularGraphExtension G f hf).equation z j := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [terminalExtensionEquationExpressions, Fin.append_left]
    refine ⟨(terminalFlattenExpression_regular _ _ _).mpr ?_, ?_⟩
    · apply (liftCallFreeTerminal_regular _ _ _ _).mpr
      change (E i).RegularAt (firstBlockCLM (a + d) r (terminalFlattenCoordinates a d r z))
      rw [terminalFlattenCoordinates_first]
      exact (hE _ hz i).1
    · rw [terminalFlattenExpression_eval, liftCallFreeTerminal_eval]
      change (E i).eval (firstBlockCLM (a + d) r (terminalFlattenCoordinates a d r z)) = _
      rw [terminalFlattenCoordinates_first, (hE _ hz i).2]
      exact (Fin.append_left _ _ i).symm
  · simp only [terminalExtensionEquationExpressions, Fin.append_right]
    refine ⟨(terminalFlattenExpression_regular _ _ _).mpr ?_, ?_⟩
    · apply terminalExplicitGraphExpression_regular
      rw [terminalFlattenCoordinates_first]
      exact hf _ hz i
    · rw [terminalFlattenExpression_eval, terminalExplicitGraphExpression_eval]
      change lastBlockCLM (a + d) r (terminalFlattenCoordinates a d r z) i -
        (f i).eval (firstBlockCLM (a + d) r (terminalFlattenCoordinates a d r z)) = _
      rw [terminalFlattenCoordinates_first, terminalFlattenCoordinates_last]
      change _ = Fin.append (G.equation (terminalExtensionOldProjection a d r z))
        (terminalExtensionNewProjection a d r z - terminalExplicitBranch f (terminalExtensionOldProjection a d r z))
          (i.natAdd d)
      rw [Fin.append_right]
      rfl

end Hilbert16.RawPackets
