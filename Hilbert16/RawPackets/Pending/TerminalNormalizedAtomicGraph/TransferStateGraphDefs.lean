import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeExtensionDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Successive transfer states with finite equations and old jets -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

def terminalStateCoordinate {a d r calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + r)))
    (j : Fin r) : TerminalExpression P := .coordinate (terminalFlattenEmbedding a d r (j.natAdd (a + d)))

theorem terminalStateCoordinate_eval {a d r calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + r)))
    (j : Fin r) (z : Space (a + (d + r))) :
    (terminalStateCoordinate P j).eval z = terminalExtensionNewProjection a d r z j := by
  have h := congrFun (terminalFlattenCoordinates_eq_embedding z) (j.natAdd (a + d))
  exact h.symm.trans (congrFun (terminalFlattenCoordinates_last z) j)

/-- A source-backed state graph retains its original branch coordinates,
its appended argument coordinates, and its independent ambient restrictions.
Every old derivative is a finite expression on the same actual calls.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
def TerminalTransferStateGraph {a old : ℕ} (original : RegularGraph a old)
    (U : Set (Space a)) (value : Space a → ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ (r calls : ℕ) (f : Fin r → CallFreeTerminalExpression (a + old))
    (G : RegularGraph a ((old + r) + 1)) (P : Fin calls → PrimitiveCall (a + ((old + r) + 1)))
    (E : Fin ((old + r) + 1) → TerminalExpression P)
    (H : Fin a → Fin ((old + r) + 1) → TerminalExpression P)
    (jet : List (Fin a) → TerminalExpression P),
    G.base = U ∧
    (∀ x, firstBlockCLM (old + r) 1 (G.branch x) = Fin.append (original.branch x)
      (terminalExplicitBranch f (Fin.append x (original.branch x)))) ∧
    (∀ z ∈ G.ambient,
      let p := terminalExtensionOldProjection a old r (terminalExtensionOldProjection a (old + r) 1 z)
      p ∈ original.ambient ∧ ∀ j, (f j).RegularAt p) ∧
    (∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j) ∧
    (∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain) ∧
    (∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z) ∧
    (∀ x ∈ U, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j) ∧
    (∀ x ∈ U, lastBlockCLM (old + r) 1 (G.branch x) 0 = value x) ∧
    (∀ z ∈ G.ambient, ∀ word, (jet word).RegularAt z) ∧
    (∀ word x, x ∈ U → (jet word).eval (Fin.append x (G.branch x)) = independentJet word value x) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library) ∧
    ∀ j, Nonempty (TerminalCallSequenceRegime (P j) (fun n => Fin.append (sequence n) (G.branch (sequence n))))

end Hilbert16.RawPackets
