import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogDerivativeIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite implicit action derivatives from the original transfer controls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAActionLogFiniteJetsAt (C : AdditiveACertificate K S) (A : ℝ) : Prop :=
  (∀ i j z, z ∈ additiveAActionLogAmbient C A → (additiveAActionLogPartialExpressions C A i j).RegularAt z) ∧
    (∀ x ∈ additiveAMiddleCutDomain C A, ∀ i j,
      (additiveAActionLogPartialExpressions C A i j).eval (terminalBranchLift (additiveAActionLogBranch C A) x) =
        fderiv ℝ (additiveAActionLogBranch C A) x (Pi.single i 1) j) ∧
    (∀ word j z, z ∈ additiveAActionLogAmbient C A → (additiveAActionLogBranchJet C A word j).RegularAt z) ∧
    ∀ word j x, x ∈ additiveAMiddleCutDomain C A →
      (additiveAActionLogBranchJet C A word j).eval (terminalBranchLift (additiveAActionLogBranch C A) x) =
        independentJet word (fun y => additiveAActionLogBranch C A y j) x

def AdditiveAOriginalActionLogJetControls (C : AdditiveACertificate K S) (sequence : ℕ → Space a) : Prop :=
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
    AdditiveAActionLogFiniteJetsAt C A

/-- Actual original graph controls supply explicit finite expressions for
every old independent action-log derivative, with declared nonzero divisors
on the whole graph ambient domain. SAME actual graph, source, cut,
subsequence, full transfer formula and normalized chambers are retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_original_action_log_jets (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (controls : AdditiveAOriginalActionLogGraphControls C sequence) :
    AdditiveAOriginalActionLogJetControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite⟩ := controls
  refine ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite,
    ?_, ?_, ?_, ?_⟩
  · exact fun i j z hz => additiveAActionLogPartialExpressions_regular C A i z hz j
  · exact fun x hx i j => congrFun (additiveAActionLogPartialExpressions_derivative C A hA i hx) j
  · exact fun word j z hz => additiveAActionLogBranchJet_regular C A word j z hz
  · exact fun word j x hx => additiveAActionLogBranchJet_eval C A hA word j hx

end Hilbert16.RawPackets
