import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Compiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Families
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
/-! # Finite terminal expressions have polynomial atom graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint

/- Compile finite syntax by adjoining its actual intermediate values.
Clear inverse equations with their nonzero guards, and rational powers
with positive polynomial-root equations. Analytic operations read copied
argument slots; their strict old guards remain in the ambient domain. -/
/-- Every fixed finite collection has one exact regular polynomial graph
on its original open regular domain, with the same independent primitive
calls and all graph equations retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–778,838–879. -/
theorem polynomial_expression_graph_exists {d calls rows : ℕ}
    (P : Fin calls → PrimitiveCall d) (expression : Fin rows → TerminalExpression P)
    (U : Set (Space d)) (openU : IsOpen U)
    (regular : ∀ x ∈ U, ∀ i, (expression i).RegularAt x) :
    ∃ extra : ℕ, ∃ A : ExpressionGraph P expression U extra, A.graph.base = U := by
  obtain ⟨extra, C, value, hvalue⟩ := polynomial_graph_family openU rows
    (fun i => (expression i).eval)
    (fun i => polynomial_graph_expression P U openU (expression i)
      (fun x hx => regular x hx i))
  exact ⟨extra, C.finish expression value hvalue, C.base⟩

end Hilbert16.RawPackets.TerminalAtomicAssembly
