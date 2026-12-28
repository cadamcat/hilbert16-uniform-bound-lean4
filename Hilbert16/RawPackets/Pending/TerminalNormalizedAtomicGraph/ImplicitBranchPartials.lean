import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CramerExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteLinearMatrix
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitEquationPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphDirection
/-! # Finite formulas for every first derivative of an implicit graph branch -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.MatchingSystems

variable {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a+d)}

def terminalImplicitDeterminant (E : Fin d → TerminalExpression P) : TerminalExpression P :=
  terminalDet (terminalImplicitStateExpressions E)

def terminalImplicitBranchPartials (E : Fin d → TerminalExpression P) (i : Fin a) (j : Fin d) :
    TerminalExpression P :=
  .mul (terminalCramerExpression (terminalImplicitStateExpressions E) (terminalImplicitOldColumn E i) j)
    (.inv (terminalImplicitDeterminant E))

theorem terminalImplicitDeterminant_regular (E : Fin d → TerminalExpression P) (z : Space (a+d))
    (hE : ∀ j, (E j).RegularAt z) : (terminalImplicitDeterminant E).RegularAt z :=
  regularAt_terminalDet _ z (fun j k => TerminalExpression.regularAt_partialDeriv _ _ (hE j))

theorem terminalImplicitBranchPartials_regular (E : Fin d → TerminalExpression P) (z : Space (a+d))
    (hE : ∀ j, (E j).RegularAt z) (hdet : (terminalImplicitDeterminant E).eval z ≠ 0) (i : Fin a) (j : Fin d) :
    (terminalImplicitBranchPartials E i j).RegularAt z := by
  refine ⟨terminalCramerExpression_regular _ _ j z ?_ ?_,terminalImplicitDeterminant_regular E z hE,hdet⟩
  · intro r c
    exact TerminalExpression.regularAt_partialDeriv _ _ (hE r)
  · intro r
    exact ⟨trivial,TerminalExpression.regularAt_partialDeriv _ _ (hE r)⟩

theorem terminalImplicitDeterminant_ne_zero (G : RegularGraph a d) (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    {x : Space a} (hx : x ∈ G.base) :
    (terminalImplicitDeterminant E).eval (Fin.append x (G.branch x)) ≠ 0 := by
  rw [terminalImplicitDeterminant,eval_terminalDet]
  change (Matrix.of (fun j k => (terminalImplicitStateExpressions E j k).eval
    (Fin.append x (G.branch x)))).det ≠ 0
  rw [show Matrix.of (fun j k => (terminalImplicitStateExpressions E j k).eval
      (Fin.append x (G.branch x))) = terminalCLMMatrix
        (fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x)) from
    terminalImplicitStateExpressions_matrix G E hE hx]
  exact terminalCLMMatrix_det_ne_zero _ (G.regular x hx).1

/-- Cramer determinants solve the actual differentiated graph equation.
All independent old directions and state cross terms remain in the formula.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalImplicitBranchPartials_eval (G : RegularGraph a d) (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    {x : Space a} (hx : x ∈ G.base) (i : Fin a) (j : Fin d) :
    (terminalImplicitBranchPartials E i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j := by
  let A := fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x)
  let old := fderiv ℝ G.equation (Fin.append x (G.branch x)) (Fin.append (Pi.single i 1) 0)
  let v := fderiv ℝ G.branch x (Pi.single i 1)
  have hdir : old+A v=0 := terminalRegularGraph_direction G x (Pi.single i 1) hx
  have hv : (terminalCLMMatrix A).mulVec v = -old := by
    rw [terminalCLMMatrix_mulVec]
    calc A v = (old+A v)-old := by abel
         _ = -old := by rw [hdir,zero_sub]
  have hJ : Matrix.of (fun r c => (terminalImplicitStateExpressions E r c).eval
      (Fin.append x (G.branch x))) = terminalCLMMatrix A := terminalImplicitStateExpressions_matrix G E hE hx
  have hb := terminalImplicitOldColumn_direction G E hE hx i
  change (terminalCramerExpression (terminalImplicitStateExpressions E) (terminalImplicitOldColumn E i) j).eval
    (Fin.append x (G.branch x)) * ((terminalImplicitDeterminant E).eval (Fin.append x (G.branch x)))⁻¹ = _
  rw [terminalCramerExpression_eval,terminalImplicitDeterminant,eval_terminalDet,hJ,hb]
  exact terminalCramer_solution (terminalCLMMatrix A) v (-old)
    (terminalCLMMatrix_det_ne_zero A (G.regular x hx).1) hv j

end Hilbert16.RawPackets
