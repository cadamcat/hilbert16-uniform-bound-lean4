import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteStableLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # Concrete plan on an additive endpoint residual

The slow limit chooses its residual library before the fast cut. That
library keeps the concrete plan of the stable factory.
Source: 10-terminal.tex:333–347,890–945,973–1029;
11-counting.tex:724–778; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem additiveA_endpoint_residual_forward_source {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (right : Bool) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (p : AdditiveAEndpointTuple S) (hδ : |p.1| < 1 / 4) (hM : 0 ≤ p.2.2.2.2)
    (hη : ‖p.2.2.2.1 - S.parameterCenter‖ < S.parameterRadius)
    (hslow : Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence n)))
      atTop (𝓝 (additiveAEndpointTupleSlow p))) :
    ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow p),
      ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow p),
        ∃ Q : StableResidualSource B, PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨ρ, _, hρS, hprofile⟩ := additiveAEndpoint_limiting_profile_room C working A hA right
    sequence admitted p hδ hM hslow
  obtain ⟨b⟩ := additiveAActionStableField_of_profile_room S p.2.2.2.1 p.2.1 p.1 p.2.2.2.2 ρ
    hδ hM hη hρS hprofile
  obtain ⟨B⟩ := stable_residual_field_exists b.spec (additiveAEndpointTupleSlow p) (by
    change ‖additiveAEndpointTupleSlow p - additiveAEndpointTupleSlow p‖ < b.radius
    simpa only [sub_self, norm_zero] using b.radius_positive)
  obtain ⟨Q, hQ⟩ := stable_residual_source_with_forwardPlanSources B
  exact ⟨b, B, Q, hQ⟩

theorem additiveA_endpoint_residual_concrete_source {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (right : Bool) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (p : AdditiveAEndpointTuple S) (hδ : |p.1| < 1 / 4) (hM : 0 ≤ p.2.2.2.2)
    (hη : ‖p.2.2.2.1 - S.parameterCenter‖ < S.parameterRadius)
    (hslow : Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence n)))
      atTop (𝓝 (additiveAEndpointTupleSlow p))) :
    ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow p),
      ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow p),
        ∃ Q : StableResidualSource B, PrimitiveLibraryConcretePlanSources Q.library := by
  obtain ⟨b, B, Q, hQ⟩ :=
    additiveA_endpoint_residual_forward_source C working A hA right sequence admitted p hδ hM hη hslow
  exact ⟨b, B, Q, hQ.concretePlans⟩

#print axioms additiveA_endpoint_residual_forward_source

end Hilbert16.RawPackets
