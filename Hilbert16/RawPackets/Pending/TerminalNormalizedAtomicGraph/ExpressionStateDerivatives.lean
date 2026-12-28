import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Full old derivatives of successive primitive transfer states -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

def terminalStateBranchPartials {a d r calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (H : Fin a → Fin d → TerminalExpression P) (f : Fin r → TerminalExpression P)
    (i : Fin a) : Fin (d + r) → TerminalExpression (fun j => terminalExtendCall r (P j)) :=
  Fin.append (fun j => terminalExtendExpression r (H i j))
    (fun j => terminalExtendExpression r (terminalBranchPartial H i (f j)))

theorem terminalStateBranchPartials_regular {a d r calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (H : Fin a → Fin d → TerminalExpression P) (f : Fin r → TerminalExpression P)
    (z : Space (a + (d + r)))
    (hH : ∀ i j, (H i j).RegularAt (terminalExtensionOldProjection a d r z))
    (hf : ∀ j, (f j).RegularAt (terminalExtensionOldProjection a d r z)) (i : Fin a) (j : Fin (d + r)) :
    (terminalStateBranchPartials H f i j).RegularAt z := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [terminalStateBranchPartials, Fin.append_left]
    exact (terminalExtendExpression_regular _ _ _).mpr (hH i k)
  · simp only [terminalStateBranchPartials, Fin.append_right]
    exact (terminalExtendExpression_regular _ _ _).mpr (terminalBranchPartial_regular H i (f k) _ (hH i) (hf k))

/-- The appended state derivatives retain all old implicit terms and
all derivatives of the actual transfer expression. The latter may contain
primitive calls on the same independent admitted domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalStateBranchPartials_derivative {a d r calls : ℕ} (G : RegularGraph a d)
    {P : Fin calls → PrimitiveCall (a + d)} (H : Fin a → Fin d → TerminalExpression P)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (f : Fin r → TerminalExpression P) (hf : ∀ z ∈ G.ambient, ∀ j, (f j).RegularAt z)
    {x : Space a} (hx : x ∈ G.base) (i : Fin a) (j : Fin (d + r)) :
    (terminalStateBranchPartials H f i j).eval
      (Fin.append x ((terminalExpressionGraphExtension G f hf).branch x)) =
        fderiv ℝ (terminalExpressionGraphExtension G f hf).branch x (Pi.single i 1) j := by
  let T := terminalExpressionGraphExtension G f hf
  have hpi := Hilbert16.TerminalRecords.fderiv_pi_component T.branch x (Pi.single i 1) j
    (fun k => (analyticAt_pi_iff.mp (T.branch_analytic x hx) k).differentiableAt)
  rw [hpi]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [terminalStateBranchPartials, Fin.append_left]
    rw [terminalExtendExpression_eval, terminalExpressionGraphExtension_branch,
      terminalExtensionOldProjection_append, hH x hx i k]
    have heq : (fun y => T.branch y (k.castAdd r)) = fun y => G.branch y k := by
      funext y
      change (terminalExpressionGraphExtension G f hf).branch y _ = _
      rw [terminalExpressionGraphExtension_branch, Fin.append_left]
    rw [heq]
    exact (Hilbert16.TerminalRecords.fderiv_pi_component G.branch x (Pi.single i 1) k
      (fun l => (analyticAt_pi_iff.mp (G.branch_analytic x hx) l).differentiableAt))
  · simp only [terminalStateBranchPartials, Fin.append_right]
    rw [terminalExtendExpression_eval, terminalExpressionGraphExtension_branch,
      terminalExtensionOldProjection_append]
    have heq : (fun y => T.branch y (k.natAdd d)) =
        fun y => (f k).eval (terminalBranchLift G.branch y) := by
      funext y
      change (terminalExpressionGraphExtension G f hf).branch y _ = _
      rw [terminalExpressionGraphExtension_branch, Fin.append_right]
      rfl
    rw [heq]
    exact terminalBranchPartial_eval G.branch H i (f k) x (G.branch_analytic x hx)
      (hH x hx i) (hf _ (G.tied x hx).1 k)

end Hilbert16.RawPackets
