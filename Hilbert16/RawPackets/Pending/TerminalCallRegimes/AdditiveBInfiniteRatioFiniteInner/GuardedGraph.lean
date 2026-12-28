import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Independent open guards on the actual implicit branch -/

set_option autoImplicit false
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

theorem guardedGraph_base {a d : ℕ} (G : RegularGraph a d)
    (V : Set (Space (a + d))) (hV : IsOpen V) (x : Space a) :
    x ∈ (guardedGraph G V hV).base ↔ x ∈ G.base ∧ Fin.append x (G.branch x) ∈ V := Iff.rfl

theorem guardedGraph_ambient {a d : ℕ} (G : RegularGraph a d)
    (V : Set (Space (a + d))) (hV : IsOpen V) :
    (guardedGraph G V hV).ambient = G.ambient ∩ V := rfl

theorem guardedGraph_branch {a d : ℕ} (G : RegularGraph a d)
    (V : Set (Space (a + d))) (hV : IsOpen V) :
    (guardedGraph G V hV).branch = G.branch := rfl

theorem guardedGraph_equation {a d : ℕ} (G : RegularGraph a d)
    (V : Set (Space (a + d))) (hV : IsOpen V) :
    (guardedGraph G V hV).equation = G.equation := rfl

theorem guardedGraph_eventually {a d : ℕ} (G : RegularGraph a d)
    (V : Set (Space (a + d))) (hV : IsOpen V) (x : ℕ → Space a)
    (hbase : ∀ᶠ n in atTop, x n ∈ G.base)
    (hguard : ∀ᶠ n in atTop, Fin.append (x n) (G.branch (x n)) ∈ V) :
    ∀ᶠ n in atTop, x n ∈ (guardedGraph G V hV).base := hbase.and hguard

end Hilbert16.RawPackets.AdditiveBActionNormalization
