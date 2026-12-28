import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointCompleteSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleEndpointCompleteSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Original middle and endpoint controls construct the full open formula -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAFullCompositionAt (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ P : Bool → AdditiveAEndpointPiece S, (∀ right, (P right).Realizes C A right sequence) ∧
    IsOpen (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedEntry C A P) (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedMiddleArguments C Q A P) (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedMiddle C Q A P) (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedTransfer C Q A P) (additiveACompositionDomain C Q A P) ∧
    (∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Q A P) ∧
    (∀ x ∈ additiveACompositionDomain C Q A P,
      additiveAComposedEntry C A P x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A P x = additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A P x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A P x = K.transfer x) ∧
    ∀ word : List (Fin a), ∀ x ∈ additiveACompositionDomain C Q A P,
      independentJet word (additiveAComposedTransfer C Q A P) x = independentJet word K.transfer x

def AdditiveAMiddleFullCompositionControls (C : AdditiveACertificate K S) (sequence : ℕ → Space a) : Prop :=
  ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ 8 < A ∧
    Nonempty (LargeTerminalCallRoom Q.call
      (fun n => additiveAMiddleArguments C Q A (sequence (σ n)) (additiveAMiddleInput C A (sequence (σ n))))) ∧
    IsOpen (additiveAMiddleCommonDomain C Q A) ∧
    AnalyticOnNhd ℝ (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x))
      (additiveAMiddleCommonDomain C Q A) ∧
    (∀ x ∈ additiveAMiddleCommonDomain C Q A,
      Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) = additiveAMiddleOutput C A x) ∧
    (∀ᶠ n in atTop, ∀ w : ℝ, |w| < Q.room.amp →
      additiveAMiddleArguments C Q A (sequence (σ n)) w ∈ Q.room.kernel.domain) ∧
    (∀ n, sequence (σ n) ∈ additiveAMiddleCommonDomain C Q A ∧
      |additiveAMiddleInput C A (sequence (σ n))| < Q.room.amp / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Q.room.kernel.solution (additiveAMiddleArguments C Q A (sequence (σ n))
          (additiveAMiddleInput C A (sequence (σ n)))) t = additiveAMiddleState C A (sequence (σ n)) t) ∧
    AdditiveAEndpointCompleteSourcesAt C A (sequence ∘ σ) ∧
    AdditiveAFullCompositionAt C Q A (sequence ∘ σ)

/-- The actual original endpoint and middle producers supply a full
formula on one open old argument domain with an actual tail. Both endpoint
operation alternatives and SAME middle source, library, independent
chamber, selected sequence and whole-flow identities survive unchanged.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_original_full_composition (C : AdditiveACertificate K S)
    (sequence : ℕ → Space a) (middle : AdditiveAMiddleEndpointCompleteControls C sequence) :
    AdditiveAMiddleFullCompositionControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, σ, hσ, hA, room, hopen, hanalytic, hidentity,
    hindependent, hall, sources⟩ := middle
  obtain ⟨P, hP⟩ := additiveA_endpoint_pieces C A (sequence ∘ σ) sources
  have hAone : 1 < A := by linarith only [hA]
  obtain ⟨hi, ha, hm, ht⟩ := additiveA_composition_analytic C Q A hAone P (sequence ∘ σ) hP
  refine ⟨η₀, hη₀, Q, A, σ, hσ, hA, room, hopen, hanalytic, hidentity,
    hindependent, hall, sources, P, hP, additiveACompositionDomain_open C Q A hAone P, hi, ha, hm, ht,
    additiveACompositionDomain_tail C Q A P (sequence ∘ σ) hP (Eventually.of_forall fun n => (hall n).1),
    ?_, ?_⟩
  · exact fun x hx => additiveA_full_composition C Q A hAone P (sequence ∘ σ) hP hx
  · exact fun word x hx => additiveA_composition_old_jets C Q A hAone P (sequence ∘ σ) hP word hx

end Hilbert16.RawPackets
