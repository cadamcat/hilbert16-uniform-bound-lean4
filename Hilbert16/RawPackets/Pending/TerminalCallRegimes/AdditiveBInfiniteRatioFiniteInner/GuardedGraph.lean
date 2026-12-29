import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticStateGraph
/-! # Independent open guards on the actual implicit branch -/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs

/-- An independent open guard restricts the old open base by its actual
branch preimage and restricts the whole ambient by the same guard.
Source: 10-terminal.tex:916–945; 11-counting.tex:742–778. -/
def guardedGraph {a d : ℕ} (G : RegularGraph a d) (V : Set (Space (a + d)))
    (hV : IsOpen V) : RegularGraph a d := by
  have hc : ContinuousOn (terminalBranchLift G.branch) G.base := fun x hx =>
    (terminalBranchLift_analytic G.branch x (G.branch_analytic x hx)).continuousAt.continuousWithinAt
  exact terminalRegularGraphWithin
    (terminalRegularGraphOn G (G.base ∩ terminalBranchLift G.branch ⁻¹' V)
      (hc.isOpen_inter_preimage G.base_open hV) inter_subset_left)
    V hV (fun x hx => hx.2)

end Hilbert16.RawPackets.AdditiveBActionNormalization
