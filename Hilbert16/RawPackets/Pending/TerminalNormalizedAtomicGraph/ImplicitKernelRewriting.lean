import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphValueJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitBranchPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitDerivativeGraph
/-! # Complete old kernel jets from an actual finite implicit transfer identity -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a d calls : ℕ} {K : ScalarKernel a} {P : Fin calls → PrimitiveCall (a+d)}

/-- A finite implicit transfer identity gives every requested original
independent jet. The same equations, kernels and source libraries are
retained; the only additional ambient guard is the nonzero state
Jacobian determinant. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
def terminalImplicitKernelRewriting (words : Finset (List (Fin a)))
    (G : RegularGraph a d) (old : G.base ⊆ K.domain)
    (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (e : TerminalExpression P) (he : ∀ z ∈ G.ambient, e.RegularAt z)
    (hid : ∀ x ∈ G.base, e.eval (Fin.append x (G.branch x)) = K.transfer x) :
    KernelJetRewriting K words := by
  let T := terminalImplicitDerivativeGraph G E hE
  have jets := terminal_implicit_graph_value_jets G E hE e he K.transfer hid
  exact {
    extra := d
    graph := T
    old_domain := old
    callCount := calls
    call := P
    expression := fun word _ => terminalBranchJet (terminalImplicitBranchPartials E) word e
    graph_expression := E
    graph_regular := fun z hz j => (hE z hz.1 j).1
    graph_identity := fun z hz j => (hE z hz.1 j).2
    calls_admitted := fun x hx => hP _ (T.tied x hx).1.1
    regular := fun x hx word _ => (jets.1 _ (T.tied x hx).1).2 word
    identity := fun x hx word _ => (jets.2.2 word x hx).symm }

end Hilbert16.RawPackets
