import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.TerminalMixedRatioRegimes
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Endpoint ordinary operations and actual source inputs on the middle subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The actual endpoint canonical sources and the middle independent
chamber use one old subsequence and the same fixed multiplicative cut. -/
def AdditiveAMiddleEndpointInitialControls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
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
    AdditiveAEndpointInitialSourcesAt C A (sequence ∘ σ)

/-- Original middle and endpoint controls internally supply both actual
endpoint clock alternatives and the ordinary operations admitting every large
endpoint input to its SAME canonical residual source. The middle kernel,
library, chamber, open identity and whole flow survive on that sequence.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_middle_endpoint_initial_sources {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (middle : AdditiveAMiddleEndpointSourceControls C sequence) :
    AdditiveAMiddleEndpointInitialControls C sequence := by
  obtain ⟨η₀, hη₀, Q, A, σ, hσ, hA, ⟨room⟩, hopen, hanalytic, hidentity,
    hindependent, hall, sources⟩ := middle
  have hcut (n : ℕ) : sequence (σ n) ∈ additiveAMiddleCutDomain C A := (hall n).1.1
  obtain ⟨τ, hτ, hinitial⟩ := additiveA_endpoint_initial_sources C working A hA.le
    (sequence ∘ σ) hcut sources
  let κ := σ ∘ τ
  have hκ : StrictMono κ := hσ.comp hτ
  exact ⟨η₀, hη₀, Q, A, κ, hκ, hA, ⟨room.reindex τ hτ⟩, hopen, hanalytic, hidentity,
    hτ.tendsto_atTop.eventually hindependent, fun n => hall (τ n), hinitial⟩

end Hilbert16.RawPackets
