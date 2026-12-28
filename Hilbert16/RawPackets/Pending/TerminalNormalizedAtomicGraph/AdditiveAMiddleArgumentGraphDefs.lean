import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioStateJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Middle argument graphs retaining the first state and old endpoint coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddleOriginalProjection (r : ℕ) :
    Space (a + ((((3 + 2) + r) + 1) + 1)) →L[ℝ] Space (a + (3 + 2)) :=
  (terminalExtensionOldProjection a (3 + 2) r).comp
    ((terminalExtensionOldProjection a ((3 + 2) + r) 1).comp
      (terminalExtensionOldProjection a (((3 + 2) + r) + 1) 1))

/-- The actual first state and the positive middle ratio are coordinates
of a single finite graph. The middle arguments and all their old jets use
the same source layout and stay admitted on the full independent ambient.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
def AdditiveAMiddleArgumentGraph
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (U : Set (Space a)) (value : Space a → ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ (r calls : ℕ) (f : Fin r → CallFreeTerminalExpression (a + (3 + 2)))
    (G : RegularGraph a ((((3 + 2) + r) + 1) + 1))
    (P : Fin calls → PrimitiveCall (a + ((((3 + 2) + r) + 1) + 1)))
    (E : Fin ((((3 + 2) + r) + 1) + 1) → TerminalExpression P)
    (H : Fin a → Fin ((((3 + 2) + r) + 1) + 1) → TerminalExpression P)
    (args : Fin Q.call.argumentCount → TerminalExpression P)
    (jet : List (Fin a) → Fin Q.call.argumentCount → TerminalExpression P),
    G.base = U ∧
    (∀ x, firstBlockCLM ((3 + 2) + r) 1
      (firstBlockCLM (((3 + 2) + r) + 1) 1 (G.branch x)) =
      Fin.append ((additiveAExtendedEndpointGraph C A hA).branch x)
        (terminalExplicitBranch f (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)))) ∧
    (∀ z ∈ G.ambient, additiveAMiddleOriginalProjection (a := a) r z ∈
      (additiveAExtendedEndpointGraph C A hA).ambient ∧ ∀ j, (f j).RegularAt (additiveAMiddleOriginalProjection (a := a) r z)) ∧
    (∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j) ∧
    (∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain) ∧
    (∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z) ∧
    (∀ x ∈ U, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j) ∧
    (∀ x ∈ U, lastBlockCLM ((3 + 2) + r) 1
      (firstBlockCLM (((3 + 2) + r) + 1) 1 (G.branch x)) 0 = value x) ∧
    (∀ x, lastBlockCLM (((3 + 2) + r) + 1) 1 (G.branch x) 0 = (additiveAMiddleRatioExpression C A).eval x) ∧
    (∀ z ∈ G.ambient, 0 < terminalExtensionNewProjection a (((3 + 2) + r) + 1) 1 z 0) ∧
    (∀ z ∈ G.ambient, ∀ j, (args j).RegularAt z) ∧
    (∀ z ∈ G.ambient, (fun j => (args j).eval z) ∈ Q.room.kernel.domain) ∧
    (∀ x ∈ U, (fun j => (args j).eval (Fin.append x (G.branch x))) = additiveAMiddleArguments C Q A x (value x)) ∧
    (∀ z ∈ G.ambient, ∀ word j, (jet word j).RegularAt z) ∧
    (∀ word j x, x ∈ U → (jet word j).eval (Fin.append x (G.branch x)) =
      independentJet word (fun y => additiveAMiddleArguments C Q A y (value y) j) x) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library) ∧
    ∀ j, Nonempty (TerminalCallSequenceRegime (P j) (fun n => Fin.append (sequence n) (G.branch (sequence n))))

end Hilbert16.RawPackets
