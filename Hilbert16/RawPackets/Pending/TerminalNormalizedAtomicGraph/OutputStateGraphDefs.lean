import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual output-state coordinates retaining their previous primitive graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

/-- A transfer expression becomes one actual state coordinate on the
same base. Exact old projections retain all independent source domains,
and the full old chain rule gives every independent output-state jet.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
def TerminalOutputStateGraph {a d calls : ℕ} (G : RegularGraph a d)
    (P : Fin calls → PrimitiveCall (a + d)) (e : TerminalExpression P)
    (value : Space a → ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ (T : RegularGraph a (d + 1))
    (E : Fin (d + 1) → TerminalExpression (fun j => terminalExtendCall 1 (P j)))
    (H : Fin a → Fin (d + 1) → TerminalExpression (fun j => terminalExtendCall 1 (P j)))
    (jet : List (Fin a) → TerminalExpression (fun j => terminalExtendCall 1 (P j))),
    T.base = G.base ∧
    (∀ x, T.branch x = Fin.append (G.branch x) (fun _ : Fin 1 => e.eval (Fin.append x (G.branch x)))) ∧
    (∀ z ∈ T.ambient, terminalExtensionOldProjection a d 1 z ∈ G.ambient) ∧
    (∀ z ∈ T.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = T.equation z j) ∧
    (∀ z ∈ T.ambient, ∀ j, (terminalExtendCall 1 (P j)).arguments z ∈ (P j).primitive.kernel.domain) ∧
    (∀ z ∈ T.ambient, ∀ i j, (H i j).RegularAt z) ∧
    (∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (T.branch x)) =
      fderiv ℝ T.branch x (Pi.single i 1) j) ∧
    (∀ x ∈ G.base, lastBlockCLM d 1 (T.branch x) 0 = value x) ∧
    (∀ z ∈ T.ambient, (terminalExtendExpression 1 e).RegularAt z ∧ ∀ word, (jet word).RegularAt z) ∧
    (∀ word x, x ∈ G.base → (jet word).eval (Fin.append x (T.branch x)) = independentJet word value x) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library) ∧
    ∀ j, Nonempty (TerminalCallSequenceRegime (terminalExtendCall 1 (P j))
      (fun n => Fin.append (sequence n) (T.branch (sequence n))))

end Hilbert16.RawPackets
