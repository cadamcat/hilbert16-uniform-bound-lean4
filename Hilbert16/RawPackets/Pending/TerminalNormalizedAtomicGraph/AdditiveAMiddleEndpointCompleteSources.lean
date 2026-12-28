import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointCompleteSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointNormalizedSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleEndpointNormalizedSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Same middle source with both actual ordinary or large endpoint operations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The actual endpoint canonical sources and the middle independent
chamber use one old subsequence and the same fixed multiplicative cut. -/
def AdditiveAMiddleEndpointCompleteControls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a) : Prop :=
  ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ 8 < A ∧
    Nonempty (LargeTerminalCallRoom Q.call
      (fun n => additiveAMiddleArguments C Q A (sequence (σ n)) (additiveAMiddleInput C A (sequence (σ n))))) ∧
    IsOpen (additiveAMiddleCommonDomain C Q A) ∧
    AnalyticOnNhd ℝ (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x))
      (additiveAMiddleCommonDomain C Q A) ∧
    (∀ x ∈ additiveAMiddleCommonDomain C Q A,
      Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) =
        additiveAMiddleOutput C A x) ∧
    (∀ᶠ n in atTop, ∀ w : ℝ, |w| < Q.room.amp →
      additiveAMiddleArguments C Q A (sequence (σ n)) w ∈ Q.room.kernel.domain) ∧
    (∀ n, sequence (σ n) ∈ additiveAMiddleCommonDomain C Q A ∧
      |additiveAMiddleInput C A (sequence (σ n))| < Q.room.amp / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Q.room.kernel.solution (additiveAMiddleArguments C Q A (sequence (σ n))
          (additiveAMiddleInput C A (sequence (σ n)))) t = additiveAMiddleState C A (sequence (σ n)) t) ∧
    AdditiveAEndpointCompleteSourcesAt C A (sequence ∘ σ)

/-- The original actual normalized endpoint controls internally supply both
finite ordinary operations or normalized large endpoint flows/chambers while retaining SAME middle source,
library, fixed cut, selected old sequence and middle whole-flow identity.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_middle_endpoint_complete_sources {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (middle : AdditiveAMiddleEndpointNormalizedControls C sequence) :
    AdditiveAMiddleEndpointCompleteControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, σ, hσ, hA, room, hopen, hanalytic, hidentity,
    hindependent, hall, sources⟩ := middle
  have hcut (n : ℕ) : sequence (σ n) ∈ additiveAMiddleCutDomain C A := (hall n).1.1
  exact ⟨η₀, hη₀, Q, A, σ, hσ, hA, room, hopen, hanalytic, hidentity,
    hindependent, hall, additiveA_endpoint_complete_sources C working A hA.le
      (sequence ∘ σ) hcut sources⟩

end Hilbert16.RawPackets
