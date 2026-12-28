import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The same original data retain the actual middle source-call graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAOriginalMiddleCallGraphControls (C : AdditiveACertificate K S) (sequence : ℕ → Space a) : Prop :=
  ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (σ : ℕ → ℕ), StrictMono σ ∧ 8 < A ∧
    PrimitiveLibraryChartCohortSources Q.primitive.library ∧
    Nonempty (LargeTerminalCallRoom Q.call
      (fun n => additiveAMiddleArguments C Q A (sequence (σ n)) (additiveAMiddleInput C A (sequence (σ n))))) ∧
    AdditiveAFullCompositionAt C Q A (sequence ∘ σ) ∧
    (∀ n, sequence (σ n) ∈ (additiveAActionLogGraph C A hA).base) ∧
    (∀ n, Fin.append (sequence (σ n)) ((additiveAActionLogGraph C A hA).branch (sequence (σ n))) ∈
      (additiveAActionLogGraph C A hA).ambient) ∧
    (∀ n, (additiveAActionLogGraph C A hA).equation
      (Fin.append (sequence (σ n)) ((additiveAActionLogGraph C A hA).branch (sequence (σ n)))) = 0) ∧
    (∀ z ∈ (additiveAActionLogGraph C A hA).ambient, ∀ j,
      (additiveAActionLogExpressions C A j).RegularAt z ∧
      (additiveAActionLogExpressions C A j).eval z = (additiveAActionLogGraph C A hA).equation z j) ∧
    AdditiveAActionLogFiniteJetsAt C A ∧ AdditiveAEndpointFiniteExpressionsAt C A ∧
    AdditiveASingleEndpointGraphAt C A hA ∧ AdditiveAFirstEndpointArgumentsAt C A hA ∧
    AdditiveAFirstEndpointTransferGraphAt C Q A hA (sequence ∘ σ) ∧
    AdditiveAFirstEndpointStateGraphAt C Q A hA (sequence ∘ σ) ∧
    AdditiveAMiddleArgumentGraphAt C Q A hA (sequence ∘ σ) ∧
    AdditiveAMiddleCallGraphAt C Q A hA (sequence ∘ σ)

/-- The SAME original source, cut, subsequence and open composition
now carry an actual middle call, its finite graph and full old jets.
Every previous endpoint reduction and state identity is retained.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_original_middle_call_graph (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (controls : AdditiveAOriginalMiddleArgumentGraphControls C sequence) :
    AdditiveAOriginalMiddleCallGraphControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite,
    jets, endpoints, single, arguments, transfer, state, middleArgs⟩ := controls
  obtain ⟨middleRoom⟩ := room
  exact ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, ⟨middleRoom⟩, full, hbase, hanchors, hzero, hfinite,
    jets, endpoints, single, arguments, transfer, state, middleArgs,
    additiveA_middle_call_graph_from_argument_graph C Q A hA (sequence ∘ σ) middleArgs sources middleRoom⟩

end Hilbert16.RawPackets
