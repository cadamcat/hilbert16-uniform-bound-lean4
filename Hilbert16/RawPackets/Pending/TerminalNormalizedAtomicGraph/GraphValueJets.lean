import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite transfer expressions and all old derivatives on one graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

def TerminalGraphValueJets {a d calls : ℕ} (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (H : Fin a → Fin d → TerminalExpression P)
    (e : TerminalExpression P) (value : Space a → ℝ) : Prop :=
  (∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (terminalBranchJet H word e).RegularAt z) ∧
  (∀ x ∈ G.base, e.eval (Fin.append x (G.branch x)) = value x) ∧
  ∀ word x, x ∈ G.base → (terminalBranchJet H word e).eval (Fin.append x (G.branch x)) =
    independentJet word value x

/-- Every independent old derivative follows from the same open transfer
identity, with every implicit branch chain term retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminal_graph_value_jets {a d calls : ℕ} (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (H : Fin a → Fin d → TerminalExpression P)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (e : TerminalExpression P) (he : ∀ z ∈ G.ambient, e.RegularAt z)
    (value : Space a → ℝ) (hid : ∀ x ∈ G.base, e.eval (Fin.append x (G.branch x)) = value x) :
    TerminalGraphValueJets G P H e value := by
  refine ⟨fun z hz => ⟨he z hz, fun word => terminalBranchJet_regular H word e z (hHreg z hz) (he z hz)⟩, hid, ?_⟩
  intro word x hx
  have hj := terminalBranchJet_eval G.branch H word e G.base G.base_open G.branch_analytic
    (fun y hy => hHreg _ (G.tied y hy).1) hH (fun y hy => he _ (G.tied y hy).1) x hx
  refine hj.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
  exact Eventually.mono (G.base_open.mem_nhds hx) fun y hy => hid y hy

end Hilbert16.RawPackets
