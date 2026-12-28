import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphValueJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitBranchPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Full independent derivative room for a finite implicit graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.MatchingSystems

variable {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a+d)}
  (G : RegularGraph a d) (E : Fin d → TerminalExpression P)
  (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)

/-- Retain the original open base, branch and equations, restricting
only the independent ambient by the nonzero Jacobian determinant. Every
actual branch point retains this room. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
def terminalImplicitDerivativeGraph : RegularGraph a d :=
  terminalRegularGraphWithin G {z | (TerminalExpression.inv (terminalImplicitDeterminant E)).RegularAt z}
    (terminalExpression_regular_open _)
    (fun x hx => ⟨terminalImplicitDeterminant_regular E _ (fun j => (hE _ (G.tied x hx).1 j).1),
      terminalImplicitDeterminant_ne_zero G E hE hx⟩)

theorem terminalImplicitDerivativeGraph_partials {z : Space (a+d)}
    (hz : z ∈ (terminalImplicitDerivativeGraph G E hE).ambient) (i : Fin a) (j : Fin d) :
    (terminalImplicitBranchPartials E i j).RegularAt z :=
  terminalImplicitBranchPartials_regular E z (fun r => (hE z hz.1 r).1) hz.2.2 i j

/-- Every old transfer jet has a finite expression on the SAME implicit
graph, after retaining its declared nonzero divisor. The original open
identity is differentiated before graph specialization.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminal_implicit_graph_value_jets (e : TerminalExpression P)
    (he : ∀ z ∈ G.ambient, e.RegularAt z) (value : Space a → ℝ)
    (hid : ∀ x ∈ G.base, e.eval (Fin.append x (G.branch x)) = value x) :
    TerminalGraphValueJets (terminalImplicitDerivativeGraph G E hE) P
      (terminalImplicitBranchPartials E) e value :=
  terminal_graph_value_jets (terminalImplicitDerivativeGraph G E hE) P
    (terminalImplicitBranchPartials E) (fun _ hz => terminalImplicitDerivativeGraph_partials G E hE hz)
    (fun _ hx => terminalImplicitBranchPartials_eval G E hE hx)
    e (fun _ hz => he _ hz.1) value hid

end Hilbert16.RawPackets
