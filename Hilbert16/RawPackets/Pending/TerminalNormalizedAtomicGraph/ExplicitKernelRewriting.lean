import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
/-! # Exact kernel jets on graphs of ordinary terminal expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalExplicitGraphExpression {a d calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))
    (f : Fin d → CallFreeTerminalExpression a) (j : Fin d) : TerminalExpression P :=
  .add (.coordinate (j.natAdd a))
    (.mul (.constant (-1)) (liftCallFreeTerminal P (Fin.castAddEmb d) (f j)))

theorem terminalExplicitGraphExpression_regular {a d calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (f : Fin d → CallFreeTerminalExpression a)
    (z : Space (a + d)) (j : Fin d)
    (hf : (f j).RegularAt ((Hilbert16.Graphs.firstBlockCLM a d) z)) :
    (terminalExplicitGraphExpression P f j).RegularAt z :=
  ⟨trivial, trivial, (liftCallFreeTerminal_regular _ _ _ _).mpr hf⟩

theorem terminalExplicitGraphExpression_eval {a d calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (f : Fin d → CallFreeTerminalExpression a)
    (z : Space (a + d)) (j : Fin d) :
    (terminalExplicitGraphExpression P f j).eval z =
      z (j.natAdd a) - (f j).eval ((Hilbert16.Graphs.firstBlockCLM a d) z) := by
  change z (j.natAdd a) + -1 * (liftCallFreeTerminal P (Fin.castAddEmb d) (f j)).eval z = _
  rw [liftCallFreeTerminal_eval]
  change z (j.natAdd a) + -1 * (f j).eval ((Hilbert16.Graphs.firstBlockCLM a d) z) = _
  ring

/-- An exact transfer identity on an open old domain supplies every
requested old independent jet on one explicit regular graph. Its graph
equations themselves are finite terminal expressions on the full ambient
domain, and all new calls retain their original independent kernels.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def terminalExplicitKernelJetRewriting {a d calls : ℕ} (K : ScalarKernel a)
    (words : Finset (List (Fin a))) (U : Set (Space a)) (hU : IsOpen U)
    (hold : U ⊆ K.domain) (f : Fin d → CallFreeTerminalExpression a)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt x) (P : Fin calls → PrimitiveCall (a + d))
    (hc : ∀ x ∈ U, ∀ j, (P j).arguments (terminalGraphLift f x) ∈ (P j).primitive.kernel.domain)
    (e : TerminalExpression P) (he : ∀ x ∈ U, e.RegularAt (terminalGraphLift f x))
    (hidentity : ∀ x ∈ U, K.transfer x = e.eval (terminalGraphLift f x)) :
    KernelJetRewriting K words where
  extra := d
  graph := terminalExplicitGraph U hU f hf
  old_domain := hold
  callCount := calls
  call := P
  expression := fun word _ => terminalGraphJet f word e
  graph_expression := terminalExplicitGraphExpression P f
  graph_regular := fun z hz j => terminalExplicitGraphExpression_regular P f z j (hf _ hz j)
  graph_identity := by
    intro z hz j
    rw [terminalExplicitGraphExpression_eval]
    rfl
  calls_admitted := hc
  regular := fun x hx word hw => terminalGraphJet_regular f word e x (hf x hx) (he x hx)
  identity := by
    intro x hx word hw
    have hnear : K.transfer =ᶠ[𝓝 x] (fun y => e.eval (terminalGraphLift f y)) :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => hidentity y hy
    exact (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x hnear).trans
      (terminalGraphJet_eval f word e U hU hf he x hx).symm

end Hilbert16.RawPackets
