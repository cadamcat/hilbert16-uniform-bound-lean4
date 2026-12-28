import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RatioLimitSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Both actual endpoint clock alternatives and source admissions together -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def AdditiveAEndpointInitialSourcesAt {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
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
          AdditiveAEndpointFastControls C A right sequence (p right) b B Q)

/-- Both actual endpoint clocks select finite limits or place their actual
inputs in the SAME residual sources by fixed ordinary fast operations.
Every previously selected slow and input limit is retained on one subsequence.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778. -/
theorem additiveA_endpoint_initial_sources {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (sources : AdditiveAEndpointSourcesAt C A sequence) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ AdditiveAEndpointInitialSourcesAt C A (sequence ∘ σ) := by
  obtain ⟨p, hp⟩ := sources
  have hpos (right : Bool) (n : ℕ) :
      0 ≤ additiveAEndpointActionLength C A right (sequence n) :=
    (additiveAEndpointActionLength_positive C A (by linarith only [hA]) right (admitted n)).le
  obtain ⟨σ, hσ, hleft⟩ := nonnegative_ratio_limit_subsequence
    (fun n => additiveAEndpointActionLength C A false (sequence n)) (hpos false)
  obtain ⟨τ, hτ, hright⟩ := nonnegative_ratio_limit_subsequence
    (fun n => additiveAEndpointActionLength C A true (sequence (σ n))) (fun n => hpos true (σ n))
  let κ := σ ∘ τ
  have hκ : StrictMono κ := hσ.comp hτ
  have hclock (right : Bool) :
      ((∃ T : ℝ, 0 ≤ T ∧ Tendsto
        (fun n => additiveAEndpointActionLength C A right (sequence (κ n))) atTop (𝓝 T)) ∨
        Tendsto (fun n => additiveAEndpointActionLength C A right (sequence (κ n))) atTop atTop) := by
    cases right
    · rcases hleft with ⟨T, hT, hlimit⟩ | hlarge
      · exact Or.inl ⟨T, hT, hlimit.comp hτ.tendsto_atTop⟩
      · exact Or.inr (hlarge.comp hτ.tendsto_atTop)
    · exact hright
  refine ⟨κ, hκ, p, ?_⟩
  intro right
  obtain ⟨hδ, hM, hη, hv, ht, hs, hi, b, B, ⟨Q⟩⟩ := hp right
  have ht' := ht.comp hκ.tendsto_atTop
  have hs' := hs.comp hκ.tendsto_atTop
  have hi' := hi.comp hκ.tendsto_atTop
  refine ⟨hδ, hM, hη, hv, ht', hs', hi', b, B, Q, ?_⟩
  rcases hclock right with hfinite | hlarge
  · exact Or.inl hfinite
  · exact Or.inr (additiveA_endpoint_initial_source_admission C working A hA right (sequence ∘ κ)
      (fun n => admitted (κ n)) hlarge (p right) hδ hM hv hη hi' hs' b B Q)

end Hilbert16.RawPackets
