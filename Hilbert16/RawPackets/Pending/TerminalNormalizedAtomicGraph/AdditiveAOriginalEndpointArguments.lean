import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual endpoint argument expressions at the original terminal inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAFirstEndpointArgumentsAt (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) : Prop :=
  ∀ {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2))),
    (∀ x ∈ additiveAMiddleCutDomain C A,
      (fun j => (additiveAExtendedEndpointFiniteExpressions C P A (additiveAFirstEndpoint S)
        (additiveAExtendedOriginalInputExpression C P) j).eval
          (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
            additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) x ∧
      (fun j => (additiveAExtendedEndpointFastExpressions C P A (additiveAFirstEndpoint S)
        (additiveAExtendedOriginalInputExpression C P) j).eval
          (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
            additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x) ∧
    (∀ D op x, x ∈ additiveAMiddleCutDomain C A →
      (fun j => (additiveAExtendedEndpointResidualExpressions C P A (additiveAFirstEndpoint S) D op
        (additiveAExtendedOriginalInputExpression C P) j).eval
          (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
            additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op x) ∧
    (∀ word j x, x ∈ additiveAMiddleCutDomain C A →
      (additiveAExtendedEndpointTerminalJet C P A word
        (additiveAExtendedEndpointFiniteExpressions C P A (additiveAFirstEndpoint S)
          (additiveAExtendedOriginalInputExpression C P) j)).eval
            (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
              independentJet word (fun y => additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) y j) x) ∧
    ∀ word j x, x ∈ additiveAMiddleCutDomain C A →
      (additiveAExtendedEndpointTerminalJet C P A word
        (additiveAExtendedEndpointFastExpressions C P A (additiveAFirstEndpoint S)
          (additiveAExtendedOriginalInputExpression C P) j)).eval
            (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
              independentJet word (fun y => additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) y j) x

theorem additiveA_first_endpoint_argument_expressions (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) :
    AdditiveAFirstEndpointArgumentsAt C A hA := by
  intro calls P
  exact ⟨fun x hx => ⟨additiveAFirstEndpointFiniteExpressions_eval C P A hA hx,
      additiveAFirstEndpointFastExpressions_eval C P A hA hx⟩,
    fun D op x hx => additiveAFirstEndpointResidualExpressions_eval C P A hA D op hx,
    fun word j => additiveAFirstEndpointFiniteJet_eval C P A hA word j,
    fun word j => additiveAFirstEndpointFastJet_eval C P A hA word j⟩

def AdditiveAOriginalEndpointArgumentControls (C : AdditiveACertificate K S) (sequence : ℕ → Space a) : Prop :=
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
    AdditiveASingleEndpointGraphAt C A hA ∧ AdditiveAFirstEndpointArgumentsAt C A hA

/-- The original transfer supplies actual first-endpoint finite, fast and
residual argument expressions on its SAME graph and source data. All old
finite and fast argument jets and prior transfer reductions are retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem additiveA_original_endpoint_argument_expressions (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (controls : AdditiveAOriginalExtendedEndpointControls C sequence) :
    AdditiveAOriginalEndpointArgumentControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite,
    jets, endpoints, single⟩ := controls
  exact ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite,
    jets, endpoints, single, additiveA_first_endpoint_argument_expressions C A hA⟩

end Hilbert16.RawPackets
