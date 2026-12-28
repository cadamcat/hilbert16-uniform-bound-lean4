import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
/-! # Triangular finite equations for actual primitive transfer states -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

def terminalExpressionGraphExtension {a d r calls : ℕ} (G : RegularGraph a d)
    {P : Fin calls → PrimitiveCall (a + d)} (f : Fin r → TerminalExpression P)
    (hf : ∀ z ∈ G.ambient, ∀ j, (f j).RegularAt z) : RegularGraph a (d + r) :=
  terminalAnalyticGraphExtension G (fun z j => (f j).eval z)
    (fun z hz => AnalyticAt.pi fun j => TerminalExpression.analyticAt_eval (f j) (hf z hz j))

theorem terminalExpressionGraphExtension_branch {a d r calls : ℕ} (G : RegularGraph a d)
    {P : Fin calls → PrimitiveCall (a + d)} (f : Fin r → TerminalExpression P)
    (hf : ∀ z ∈ G.ambient, ∀ j, (f j).RegularAt z) (x : Space a) :
    (terminalExpressionGraphExtension G f hf).branch x =
      Fin.append (G.branch x) (fun j => (f j).eval (Fin.append x (G.branch x))) := rfl

def terminalStateEquationExpressions {a d r calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (E : Fin d → TerminalExpression P) (f : Fin r → TerminalExpression P) :
    Fin (d + r) → TerminalExpression (fun j => terminalExtendCall r (P j)) :=
  Fin.append (fun j => terminalExtendExpression r (E j)) (fun j =>
    .add (.coordinate (terminalFlattenEmbedding a d r (j.natAdd (a + d))))
      (.mul (.constant (-1)) (terminalExtendExpression r (f j))))

/-- Actual transfer expressions, including primitive calls, are adjoined
as state equations. Their regularity is required on the independent
ambient domain, and the new state Jacobian has an identity diagonal block.
Source: 10-terminal.tex:916–945; 11-counting.tex:742–778. -/
theorem terminalStateEquationExpressions_finite {a d r calls : ℕ} (G : RegularGraph a d)
    {P : Fin calls → PrimitiveCall (a + d)} (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (f : Fin r → TerminalExpression P) (hf : ∀ z ∈ G.ambient, ∀ j, (f j).RegularAt z)
    (z : Space (a + (d + r))) (hz : z ∈ (terminalExpressionGraphExtension G f hf).ambient) :
    ∀ j, (terminalStateEquationExpressions E f j).RegularAt z ∧
      (terminalStateEquationExpressions E f j).eval z = (terminalExpressionGraphExtension G f hf).equation z j := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [terminalStateEquationExpressions, Fin.append_left]
    refine ⟨(terminalExtendExpression_regular _ _ _).mpr (hE _ hz i).1, ?_⟩
    rw [terminalExtendExpression_eval, (hE _ hz i).2]
    exact (Fin.append_left _ _ i).symm
  · simp only [terminalStateEquationExpressions, Fin.append_right]
    refine ⟨⟨trivial, trivial, (terminalExtendExpression_regular _ _ _).mpr (hf _ hz i)⟩, ?_⟩
    change z (terminalFlattenEmbedding a d r (i.natAdd (a + d))) +
      (-1) * (terminalExtendExpression r (f i)).eval z = _
    rw [terminalExtendExpression_eval]
    have hnew : z (terminalFlattenEmbedding a d r (i.natAdd (a + d))) =
        terminalExtensionNewProjection a d r z i := by
      have h := congrFun (terminalFlattenCoordinates_eq_embedding z) (i.natAdd (a + d))
      exact h.symm.trans (congrFun (terminalFlattenCoordinates_last z) i)
    rw [hnew]
    change _ = Fin.append (G.equation (terminalExtensionOldProjection a d r z))
      (terminalExtensionNewProjection a d r z - (fun j => (f j).eval (terminalExtensionOldProjection a d r z))) (i.natAdd d)
    rw [Fin.append_right]
    simp only [Pi.sub_apply, neg_one_mul, sub_eq_add_neg]

end Hilbert16.RawPackets
