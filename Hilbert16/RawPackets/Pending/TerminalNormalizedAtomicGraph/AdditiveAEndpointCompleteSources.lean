import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointNormalizedSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Both actual endpoint pieces with ordinary or normalized large operations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def AdditiveAEndpointCompleteSourcesAt {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (A : ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
    |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
    ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
    |(p right).2.2.1| < S.stateRadius ∧
    Tendsto (fun n => additiveAEndpointTuple C A right (sequence n)) atTop (𝓝 (p right)) ∧
    Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence n)))
      atTop (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
    Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0)
      atTop (𝓝 (p right).2.2.1) ∧
    ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
      ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)), ∃ Q : StableResidualSource B,
        (AdditiveAEndpointFiniteControls C A right sequence (p right) ∨
          AdditiveAEndpointLargeControls C A right sequence (p right) b B Q)

/-- Every actual endpoint now has either a finite ordinary operation at
its full independent limit or a SAME-source normalized large chamber and
whole-flow identity. BOTH choices retain the same original selected sequence.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_endpoint_complete_sources {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (normalized : AdditiveAEndpointNormalizedSourcesAt C A sequence) :
    AdditiveAEndpointCompleteSourcesAt C A sequence := by
  obtain ⟨p, hp⟩ := normalized
  refine ⟨p, ?_⟩
  intro right
  obtain ⟨hδ, hM, hη, hv, ht, hs, hi, b, B, Q, alternatives⟩ := hp right
  refine ⟨hδ, hM, hη, hv, ht, hs, hi, b, B, Q, ?_⟩
  rcases alternatives with ⟨T, hTnonnegative, hT⟩ | hlarge
  · exact Or.inl (additiveA_endpoint_finite_operation C working A hA right sequence admitted (p right)
      hδ hM hη ht hs hi T hTnonnegative hT)
  · exact Or.inr hlarge

end Hilbert16.RawPackets
