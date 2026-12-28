import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # One actual endpoint regular graph from the original transfer controls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveASingleEndpointGraphAt (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) : Prop :=
  (∀ z ∈ (additiveAExtendedEndpointGraph C A hA).ambient, ∀ j,
    (additiveAExtendedEndpointEquations C A j).RegularAt z ∧
      (additiveAExtendedEndpointEquations C A j).eval z = (additiveAExtendedEndpointGraph C A hA).equation z j) ∧
  (∀ word j z, z ∈ (additiveAExtendedEndpointGraph C A hA).ambient →
    (additiveAExtendedEndpointBranchJet C Fin.elim0 A word j).RegularAt z) ∧
  (∀ word j x, x ∈ additiveAMiddleCutDomain C A →
    (additiveAExtendedEndpointBranchJet C Fin.elim0 A word j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
        independentJet word (fun y => (additiveAExtendedEndpointGraph C A hA).branch y j) x) ∧
  (∀ right word j z, z ∈ (additiveAExtendedEndpointGraph C A hA).ambient →
    (additiveAExtendedEndpointParameterJet C Fin.elim0 A right word j).RegularAt z) ∧
  ∀ right word j x, x ∈ additiveAMiddleCutDomain C A →
    (additiveAExtendedEndpointParameterJet C Fin.elim0 A right word j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
        independentJet word (fun y => additiveAEndpointActionParameters C A right y j) x

theorem additiveA_single_endpoint_graph (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) :
    AdditiveASingleEndpointGraphAt C A hA :=
  ⟨fun z hz => additiveAExtendedEndpointEquations_finite C A hA z hz,
    fun word j z hz => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA word j hz,
    fun word j x hx => additiveAExtendedEndpointBranchJet_eval C Fin.elim0 A hA word j hx,
    fun right word j z hz => additiveAExtendedEndpointParameterJet_regular C Fin.elim0 A hA right word j hz,
    fun right word j x hx => additiveAExtendedEndpointParameterJet_eval C Fin.elim0 A hA right word j hx⟩

def AdditiveAOriginalExtendedEndpointControls (C : AdditiveACertificate K S) (sequence : ℕ → Space a) : Prop :=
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
    AdditiveASingleEndpointGraphAt C A hA

/-- The same original source, cut, anchors and independent chamber now
carry one actual five-coordinate regular graph, its finite equations,
all branch jets and all actual endpoint-parameter jets.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_original_extended_endpoint_graph (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (controls : AdditiveAOriginalEndpointExpressionControls C sequence) :
    AdditiveAOriginalExtendedEndpointControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite, jets, endpoints⟩ := controls
  exact ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite, jets, endpoints,
    additiveA_single_endpoint_graph C A hA⟩

end Hilbert16.RawPackets
