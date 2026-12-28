import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalLastTransferGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Complete finite graphs for the original additive transfer and its jets -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalModels
open scoped Topology

def TerminalCompleteKernelGraph {a : ℕ} (K : ScalarKernel a) (U : Set (Space a))
    (sequence : ℕ → Space a) : Prop :=
  ∃ (d calls : ℕ) (F : RegularGraph a d) (P : Fin calls → PrimitiveCall (a + d))
    (E : Fin d → TerminalExpression P) (H : Fin a → Fin d → TerminalExpression P)
    (e : TerminalExpression P) (jet : List (Fin a) → TerminalExpression P),
    F.base = U ∧
    (∀ z ∈ F.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = F.equation z j) ∧
    (∀ z ∈ F.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain) ∧
    (∀ z ∈ F.ambient, ∀ i j, (H i j).RegularAt z) ∧
    (∀ x ∈ U, ∀ i j, (H i j).eval (Fin.append x (F.branch x)) = fderiv ℝ F.branch x (Pi.single i 1) j) ∧
    (∀ z ∈ F.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z) ∧
    (∀ x ∈ U, e.eval (Fin.append x (F.branch x)) = K.transfer x) ∧
    (∀ word x, x ∈ U → (jet word).eval (Fin.append x (F.branch x)) = independentJet word K.transfer x) ∧
    (∀ x ∈ U, Function.Bijective (fderiv ℝ (fun y => F.equation (Fin.append x y)) (F.branch x))) ∧
    (∀ x ∈ U, ∀ y, Fin.append x y ∈ F.ambient → F.equation (Fin.append x y) = 0 → y = F.branch x) ∧
    (∀ᶠ n in atTop, Fin.append (sequence n) (F.branch (sequence n)) ∈ F.ambient ∧
      F.equation (Fin.append (sequence n) (F.branch (sequence n))) = 0) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library) ∧
    ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (F.branch (sequence n))))

end Hilbert16.RawPackets
