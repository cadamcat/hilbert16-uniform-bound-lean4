import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Independent call admission and a regular transfer expression on the same kernel graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {words : Finset (List (Fin a))}

def terminalKernelCallDomain (R : KernelJetRewriting K words) : Set (Space (a+R.extra)) :=
  ⋂ j, {z | (R.call j).arguments z ∈ (R.call j).primitive.kernel.domain}

theorem terminalKernelCallDomain_open (R : KernelJetRewriting K words) :
    IsOpen (terminalKernelCallDomain R) :=
  isOpen_iInter_of_finite fun j => (R.call j).primitive.kernel.domain_open.preimage
    (continuous_pi fun i => continuous_apply ((R.call j).slot i))

/-- Restrict only the independent ambient to the finitely many actual
call-admission sets and the regular locus of the requested transfer
expression. The original branch, equations, base and canonical calls
are retained literally; every original base point is still tied.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def terminalKernelRewritingValueGraph (R : KernelJetRewriting K words) (hzero : [] ∈ words) :
    RegularGraph a R.extra :=
  terminalRegularGraphWithin R.graph
    (terminalKernelCallDomain R ∩ {z | (R.expression [] hzero).RegularAt z})
    ((terminalKernelCallDomain_open R).inter (terminalExpression_regular_open _))
    (fun x hx => ⟨mem_iInter.mpr (R.calls_admitted x hx),R.regular x hx [] hzero⟩)

theorem terminalKernelRewritingValueGraph_finite (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+R.extra)} (hz : z ∈ (terminalKernelRewritingValueGraph R hzero).ambient) :
    ∀ j, (R.graph_expression j).RegularAt z ∧
      (R.graph_expression j).eval z = (terminalKernelRewritingValueGraph R hzero).equation z j :=
  fun j => ⟨R.graph_regular z hz.1 j,R.graph_identity z hz.1 j⟩

theorem terminalKernelRewritingValueGraph_calls (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+R.extra)} (hz : z ∈ (terminalKernelRewritingValueGraph R hzero).ambient) :
    ∀ j, (R.call j).arguments z ∈ (R.call j).primitive.kernel.domain := mem_iInter.mp hz.2.1

theorem terminalKernelRewritingValueGraph_value_regular (R : KernelJetRewriting K words) (hzero : [] ∈ words)
    {z : Space (a+R.extra)} (hz : z ∈ (terminalKernelRewritingValueGraph R hzero).ambient) :
    (R.expression [] hzero).RegularAt z := hz.2.2

end Hilbert16.RawPackets
