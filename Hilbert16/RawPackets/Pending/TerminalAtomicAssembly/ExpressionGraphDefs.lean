import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Polynomial atom graphs with the original primitive calls retained -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

/-- Adjoining coordinates preserves the literal primitive and its source library. -/
def prefixCall {d : ℕ} (extra : ℕ) (P : PrimitiveCall d) : PrimitiveCall (d + extra) where
  argumentCount := P.argumentCount
  primitive := P.primitive
  slot := P.slot.trans (Fin.castAddEmb extra)

/-- A finite polynomial compilation keeps the original independent inputs,
all graph equations and their open restrictions. Calls are the original
calls on the first coordinate block. No limit or room is assumed here.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–778,838–879. -/
structure ExpressionGraph {d calls rows : ℕ} (P : Fin calls → PrimitiveCall d)
    (expression : Fin rows → TerminalExpression P) (U : Set (Space d)) (extra : ℕ) where
  graph : RegularGraph d extra
  base_subset : graph.base ⊆ U
  ambient_base : ∀ z ∈ graph.ambient, (fun j => z (Fin.castAdd extra j)) ∈ U
  atomCount : ℕ
  atom : Fin atomCount → TerminalAtom (fun j => prefixCall extra (P j))
  atom_regular : ∀ z ∈ graph.ambient, ∀ i, (atom i).RegularAt z
  value : Fin rows → RealPacketPolynomial atomCount
  value_identity : ∀ x ∈ graph.base, ∀ i,
    (value i).eval (fun j => (atom j).eval (Fin.append x (graph.branch x))) =
      (expression i).eval x
  equation : Fin extra → RealPacketPolynomial atomCount
  equation_identity : ∀ z ∈ graph.ambient, ∀ i,
    (equation i).eval (fun j => (atom j).eval z) = graph.equation z i

/-- Strict ordinary-atom room is a statement about the actual selected
argument tuples; it does not assert a common bound for their derivatives.
Source: 10-terminal.tex:973–1029; 11-counting.tex:768–789,838–871. -/
def ExpressionGraph.OrdinaryLimits {d calls rows extra : ℕ}
    {P : Fin calls → PrimitiveCall d} {expression : Fin rows → TerminalExpression P}
    {U : Set (Space d)} (A : ExpressionGraph P expression U extra)
    (sequence : ℕ → Space d) : Prop :=
  ∀ i, match A.atom i with
    | .ordinaryAnalytic arity op slot =>
        ∃ limit : Space arity, limit ∈ Metric.ball op.center op.radius ∧
          Tendsto (fun q j => (Fin.append (sequence q) (A.graph.branch (sequence q))) (slot j))
            atTop (𝓝 limit)
    | _ => True

end Hilbert16.RawPackets.TerminalAtomicAssembly
