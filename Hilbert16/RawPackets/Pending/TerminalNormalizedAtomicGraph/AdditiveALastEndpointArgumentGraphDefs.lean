import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Last endpoint arguments on the same original sequential state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- The same original argument, middle-call and middle-output graphs are
kept with last-endpoint arguments on a restricted independent ambient.
All previous state, source, branch and old derivative links are retained.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
def AdditiveALastEndpointArgumentGraph
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (U : Set (Space a)) (value output : Space a → ℝ)
    (piece : AdditiveAEndpointPiece S) (sequence : ℕ → Space a) : Prop :=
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
    (∀ j, Nonempty (TerminalCallSequenceRegime (P j) (fun n => Fin.append (sequence n) (G.branch (sequence n))))) ∧
    (
  ∃ (T : RegularGraph a (((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount))
    (T_E : Fin (((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount) → TerminalExpression (terminalAppendedCallFamily P Q.call))
    (T_H : Fin a → Fin (((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount) → TerminalExpression (terminalAppendedCallFamily P Q.call))
    (T_jet : List (Fin a) → TerminalExpression (terminalAppendedCallFamily P Q.call)),
    T.base = G.base ∧
    (∀ x, T.branch x = Fin.append (G.branch x) (fun j => (args j).eval (Fin.append x (G.branch x)))) ∧
    (∀ z ∈ T.ambient, terminalExtensionOldProjection a ((((3 + 2) + r) + 1) + 1) Q.call.argumentCount z ∈ G.ambient ∧
      Q.call.arguments (terminalExtensionNewProjection a ((((3 + 2) + r) + 1) + 1) Q.call.argumentCount z) ∈ Q.call.primitive.kernel.domain) ∧
    (∀ z ∈ T.ambient, ∀ j, (T_E j).RegularAt z ∧ (T_E j).eval z = T.equation z j) ∧
    (∀ z ∈ T.ambient, ∀ j, (terminalAppendedCallFamily P Q.call j).arguments z ∈
      (terminalAppendedCallFamily P Q.call j).primitive.kernel.domain) ∧
    (∀ z ∈ T.ambient, ∀ i j, (T_H i j).RegularAt z) ∧
    (∀ x ∈ G.base, ∀ i j, (T_H i j).eval (Fin.append x (T.branch x)) =
      fderiv ℝ T.branch x (Pi.single i 1) j) ∧
    (∀ z ∈ T.ambient, (terminalAppendedSourceValue P Q.call).RegularAt z ∧ ∀ word, (T_jet word).RegularAt z) ∧
    (∀ x ∈ G.base, (terminalAppendedSourceValue P Q.call).eval (Fin.append x (T.branch x)) = output x) ∧
    (∀ word x, x ∈ G.base → (T_jet word).eval (Fin.append x (T.branch x)) = independentJet word output x) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (terminalAppendedCallFamily P Q.call j).primitive.library) ∧
    (∀ j, Nonempty (TerminalCallSequenceRegime (terminalAppendedCallFamily P Q.call j)
      (fun n => Fin.append (sequence n) (T.branch (sequence n))))) ∧
    (
  ∃ (R : RegularGraph a ((((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount) + 1))
    (R_E : Fin ((((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount) + 1) → TerminalExpression (fun j => terminalExtendCall 1 ((terminalAppendedCallFamily P Q.call) j)))
    (R_H : Fin a → Fin ((((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount) + 1) → TerminalExpression (fun j => terminalExtendCall 1 ((terminalAppendedCallFamily P Q.call) j)))
    (R_jet : List (Fin a) → TerminalExpression (fun j => terminalExtendCall 1 ((terminalAppendedCallFamily P Q.call) j))),
    R.base = T.base ∧
    (∀ x, R.branch x = Fin.append (T.branch x) (fun _ : Fin 1 => (terminalAppendedSourceValue P Q.call).eval (Fin.append x (T.branch x)))) ∧
    (∀ z ∈ R.ambient, terminalExtensionOldProjection a (((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount) 1 z ∈ T.ambient) ∧
    (∀ z ∈ R.ambient, ∀ j, (R_E j).RegularAt z ∧ (R_E j).eval z = R.equation z j) ∧
    (∀ z ∈ R.ambient, ∀ j, (terminalExtendCall 1 ((terminalAppendedCallFamily P Q.call) j)).arguments z ∈ ((terminalAppendedCallFamily P Q.call) j).primitive.kernel.domain) ∧
    (∀ z ∈ R.ambient, ∀ i j, (R_H i j).RegularAt z) ∧
    (∀ x ∈ T.base, ∀ i j, (R_H i j).eval (Fin.append x (R.branch x)) =
      fderiv ℝ R.branch x (Pi.single i 1) j) ∧
    (∀ x ∈ T.base, lastBlockCLM (((((3 + 2) + r) + 1) + 1) + Q.call.argumentCount) 1 (R.branch x) 0 = output x) ∧
    (∀ z ∈ R.ambient, (terminalExtendExpression 1 (terminalAppendedSourceValue P Q.call)).RegularAt z ∧ ∀ word, (R_jet word).RegularAt z) ∧
    (∀ word x, x ∈ T.base → (R_jet word).eval (Fin.append x (R.branch x)) = independentJet word output x) ∧
    (∀ j, PrimitiveLibraryChartCohortSources ((terminalAppendedCallFamily P Q.call) j).primitive.library) ∧
    (∀ j, Nonempty (TerminalCallSequenceRegime (terminalExtendCall 1 ((terminalAppendedCallFamily P Q.call) j))
      (fun n => Fin.append (sequence n) (R.branch (sequence n))))) ∧
    LastEndpointArgumentData C A (!additiveAFirstEndpoint S) piece R (fun j => terminalExtendCall 1 ((terminalAppendedCallFamily P Q.call) j)) R_H
      (additiveALastOriginalEmbedding a r Q.call.argumentCount)
      (terminalStateCoordinate (fun j => terminalExtendCall 1 ((terminalAppendedCallFamily P Q.call) j)) (0 : Fin 1)) output
    )
    )


end Hilbert16.RawPackets
