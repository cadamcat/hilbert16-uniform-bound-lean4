import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Joint same-source normalized endpoint flow and chamber alternatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def AdditiveAEndpointNormalizedSourcesAt {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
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
        ((∃ T : ℝ, 0 ≤ T ∧ Tendsto
          (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop (𝓝 T)) ∨
          AdditiveAEndpointLargeControls C A right sequence (p right) b B Q)

/-- BOTH actual endpoint alternatives retain their same parameter limits
and canonical sources; every large endpoint gains the independent normalized
chamber and full old-flow identity on an OPEN old argument domain.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_endpoint_normalized_sources {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (initial : AdditiveAEndpointInitialSourcesAt C A sequence) :
    AdditiveAEndpointNormalizedSourcesAt C A sequence := by
  obtain ⟨p, hp⟩ := initial
  refine ⟨p, ?_⟩
  intro right
  obtain ⟨hδ, hM, hη, hv, ht, hs, hi, b, B, Q, alternatives⟩ := hp right
  refine ⟨hδ, hM, hη, hv, ht, hs, hi, b, B, Q, ?_⟩
  rcases alternatives with hfinite | hlarge
  · exact Or.inl hfinite
  · exact Or.inr (additiveA_endpoint_large_normalized_call C working A hA right sequence admitted
      (p right) b B Q hlarge)

end Hilbert16.RawPackets
