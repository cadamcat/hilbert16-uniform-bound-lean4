import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalActionLogJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual endpoint finite graphs and jets from the original controls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAEndpointFiniteExpressionsAt (C : AdditiveACertificate K S) (A : ℝ) : Prop :=
  (∀ x ∈ additiveAMiddleCutDomain C A,
    additiveAEndpointGraphLift C A x ∈ (additiveAEndpointRatioGraph C A).ambient ∧
      (additiveAEndpointRatioGraph C A).equation (additiveAEndpointGraphLift C A x) = 0) ∧
  (∀ z ∈ (additiveAEndpointRatioGraph C A).ambient, ∀ j,
    (terminalExplicitGraphExpression Fin.elim0 (additiveAEndpointRatioExpressions C A) j).RegularAt z ∧
      (terminalExplicitGraphExpression Fin.elim0 (additiveAEndpointRatioExpressions C A) j).eval z =
        (additiveAEndpointRatioGraph C A).equation z j) ∧
  (∀ right z, z ∈ (additiveAEndpointRatioGraph C A).ambient → ∀ j,
    (additiveAEndpointParameterExpressions C A right j).RegularAt z) ∧
  (∀ right x, x ∈ additiveAMiddleCutDomain C A →
    (fun j => (additiveAEndpointParameterExpressions C A right j).eval (additiveAEndpointGraphLift C A x)) =
      additiveAEndpointActionParameters C A right x) ∧
  (∀ right word j z, z ∈ (additiveAEndpointRatioGraph C A).ambient →
    (additiveAEndpointParameterJet C A right word j).RegularAt z) ∧
  ∀ right word j x, x ∈ additiveAMiddleCutDomain C A →
    (additiveAEndpointParameterJet C A right word j).eval (additiveAEndpointGraphLift C A x) =
      independentJet word (fun y => additiveAEndpointActionParameters C A right y j) x

theorem additiveA_endpoint_finite_expressions (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) :
    AdditiveAEndpointFiniteExpressionsAt C A := by
  refine ⟨fun x hx => additiveAEndpointRatioGraph_actual_tied C A hA hx, ?_,
    fun right z hz => additiveAEndpointParameterExpressions_regular C A right hz,
    fun right x hx => additiveAEndpointParameterExpressions_eval C A hA right hx,
    fun right word j z hz => additiveAEndpointParameterJet_regular C A right word j hz,
    fun right word j x hx => additiveAEndpointParameterJet_eval C A hA right word j hx⟩
  exact fun z hz j => terminalPositiveExplicitGraph_finite_equations _ _ _ _ z hz j

def AdditiveAOriginalEndpointExpressionControls (C : AdditiveACertificate K S) (sequence : ℕ → Space a) : Prop :=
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
    AdditiveAActionLogFiniteJetsAt C A ∧ AdditiveAEndpointFiniteExpressionsAt C A

/-- The original selected controls produce the two positive endpoint
ratio graphs, every actual finite parameter expression, and all old
independent parameter jets at the SAME middle source, cut and subsequence.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem additiveA_original_endpoint_expressions (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (controls : AdditiveAOriginalActionLogJetControls C sequence) :
    AdditiveAOriginalEndpointExpressionControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite, jets⟩ := controls
  exact ⟨η₀, hη₀, Q, A, hA, σ, hσ, hAlarge, sources, room, full, hbase, hanchors, hzero, hfinite, jets,
    additiveA_endpoint_finite_expressions C A hA⟩

end Hilbert16.RawPackets
