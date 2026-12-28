import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointCompleteSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAEndpointNormalized
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Concrete residual plans on both completed endpoint alternatives

A finite clock becomes an ordinary operation. A large clock keeps the
normalized chamber. Both alternatives keep the residual concrete plan.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem additiveA_endpoint_complete_with_sources
    (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (normalized : ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
      |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
      ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
      |(p right).2.2.1| < S.stateRadius ∧
      Tendsto (fun n => additiveAEndpointTuple C A right (sequence n)) atTop (𝓝 (p right)) ∧
      Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence n)))
        atTop (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
      Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0) atTop
        (𝓝 (p right).2.2.1) ∧
      ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
        ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
          ∃ Q : StableResidualSource B, planSource Q.library ∧
            ((∃ T : ℝ, 0 ≤ T ∧ Tendsto
              (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop (𝓝 T)) ∨
              AdditiveAEndpointLargeControls C A right sequence (p right) b B Q)) :
    ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
      |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
      ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
      |(p right).2.2.1| < S.stateRadius ∧
      Tendsto (fun n => additiveAEndpointTuple C A right (sequence n)) atTop (𝓝 (p right)) ∧
      Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence n)))
        atTop (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
      Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0) atTop
        (𝓝 (p right).2.2.1) ∧
      ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
        ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
          ∃ Q : StableResidualSource B, planSource Q.library ∧
            (AdditiveAEndpointFiniteControls C A right sequence (p right) ∨
              AdditiveAEndpointLargeControls C A right sequence (p right) b B Q) := by
  obtain ⟨p, hp⟩ := normalized
  refine ⟨p, ?_⟩
  intro right
  obtain ⟨hδ, hM, hη, hv, ht, hs, hi, b, B, Q, hQ, alternatives⟩ := hp right
  refine ⟨hδ, hM, hη, hv, ht, hs, hi, b, B, Q, hQ, ?_⟩
  rcases alternatives with ⟨T, hTnonnegative, hT⟩ | hlarge
  · exact Or.inl (additiveA_endpoint_finite_operation C working A hA right sequence admitted (p right)
      hδ hM hη ht hs hi T hTnonnegative hT)
  · exact Or.inr hlarge

theorem additiveA_endpoint_complete_concrete_sources :
    type_of% (@additiveA_endpoint_complete_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)) :=
  @additiveA_endpoint_complete_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)

theorem additiveA_endpoint_complete_forward_sources :
    type_of% (@additiveA_endpoint_complete_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)) :=
  @additiveA_endpoint_complete_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)

end Hilbert16.RawPackets
