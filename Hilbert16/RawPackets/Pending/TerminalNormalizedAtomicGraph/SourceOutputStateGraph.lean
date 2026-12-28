import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # A source call and its output state on the same actual argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

/-- A source call and its appended output state retain the SAME
argument graph, finite equations and old jets. The output-state branch
projects exactly to the call graph at every point.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
def TerminalSourceOutputStateGraph {a d b calls : ℕ} (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (args : Fin b → TerminalExpression P) (value : Space a → ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ (T : RegularGraph a (d + b))
    (E : Fin (d + b) → TerminalExpression (terminalAppendedCallFamily P source))
    (H : Fin a → Fin (d + b) → TerminalExpression (terminalAppendedCallFamily P source))
    (jet : List (Fin a) → TerminalExpression (terminalAppendedCallFamily P source)),
    T.base = G.base ∧
    (∀ x, T.branch x = Fin.append (G.branch x) (fun j => (args j).eval (Fin.append x (G.branch x)))) ∧
    (∀ z ∈ T.ambient, terminalExtensionOldProjection a d b z ∈ G.ambient ∧
      source.arguments (terminalExtensionNewProjection a d b z) ∈ source.primitive.kernel.domain) ∧
    (∀ z ∈ T.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = T.equation z j) ∧
    (∀ z ∈ T.ambient, ∀ j, (terminalAppendedCallFamily P source j).arguments z ∈
      (terminalAppendedCallFamily P source j).primitive.kernel.domain) ∧
    (∀ z ∈ T.ambient, ∀ i j, (H i j).RegularAt z) ∧
    (∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (T.branch x)) =
      fderiv ℝ T.branch x (Pi.single i 1) j) ∧
    (∀ z ∈ T.ambient, (terminalAppendedSourceValue P source).RegularAt z ∧ ∀ word, (jet word).RegularAt z) ∧
    (∀ x ∈ G.base, (terminalAppendedSourceValue P source).eval (Fin.append x (T.branch x)) = value x) ∧
    (∀ word x, x ∈ G.base → (jet word).eval (Fin.append x (T.branch x)) = independentJet word value x) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (terminalAppendedCallFamily P source j).primitive.library) ∧
    (∀ j, Nonempty (TerminalCallSequenceRegime (terminalAppendedCallFamily P source j)
      (fun n => Fin.append (sequence n) (T.branch (sequence n))))) ∧
    TerminalOutputStateGraph T (terminalAppendedCallFamily P source) (terminalAppendedSourceValue P source) value sequence

/-- The already constructed source call supplies the actual next state,
with no new domain, source or flow premise. Its entire previous call graph
is kept together with the linked output-state graph.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem terminal_source_output_state_graph {a d b calls : ℕ} (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (args : Fin b → TerminalExpression P) (value : Space a → ℝ) (sequence : ℕ → Space a)
    (graph : TerminalSourceCallGraph G P source args value sequence) :
    TerminalSourceOutputStateGraph G P source args value sequence := by
  obtain ⟨T, E, H, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH, he, hvalue, hjets, sources, regimes⟩ := graph
  refine ⟨T, E, H, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH, he, hvalue, hjets, sources, regimes, ?_⟩
  exact terminal_output_state_graph T (terminalAppendedCallFamily P source) E hE hP H hHreg
    (fun x hx => hH x (by rwa [← hbase])) (terminalAppendedSourceValue P source)
    (fun z hz => (he z hz).1) value (fun x hx => hvalue x (by rwa [← hbase])) sequence sources regimes

end Hilbert16.RawPackets
