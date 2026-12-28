import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAEndpointNormalized
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleEndpointInitial
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plans through the normalized endpoint chambers

The middle plan and both residual plans stay in place while each large
endpoint gains its normalized chamber.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem additiveA_middle_endpoint_normalized_with_sources
    (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a)
    (middle :
      ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
        (Q : AdditiveAMiddleSource
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
        planSource Q.library ∧
        ∃ (A : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ 8 < A ∧
          Nonempty (LargeTerminalCallRoom Q.call
            (fun n => additiveAMiddleArguments C Q A (sequence (σ n))
              (additiveAMiddleInput C A (sequence (σ n))))) ∧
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
                (additiveAMiddleInput C A (sequence (σ n)))) t =
                  additiveAMiddleState C A (sequence (σ n)) t) ∧
          ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
            |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
            ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
            |(p right).2.2.1| < S.stateRadius ∧
            Tendsto (fun n => additiveAEndpointTuple C A right (sequence (σ n))) atTop
              (𝓝 (p right)) ∧
            Tendsto (fun n => additiveAEndpointTupleSlow
              (additiveAEndpointTuple C A right (sequence (σ n)))) atTop
                (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
            Tendsto (fun n => additiveAEndpointActionState C A right (sequence (σ n)) 0) atTop
              (𝓝 (p right).2.2.1) ∧
            ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
              ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
                ∃ Qr : StableResidualSource B, planSource Qr.library ∧
                  ((∃ T : ℝ, 0 ≤ T ∧ Tendsto
                    (fun n => additiveAEndpointActionLength C A right (sequence (σ n))) atTop (𝓝 T)) ∨
                    AdditiveAEndpointFastControls C A right (sequence ∘ σ) (p right) b B Qr)) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      planSource Q.library ∧
      ∃ (A : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ 8 < A ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => additiveAMiddleArguments C Q A (sequence (σ n))
            (additiveAMiddleInput C A (sequence (σ n))))) ∧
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
              (additiveAMiddleInput C A (sequence (σ n)))) t =
                additiveAMiddleState C A (sequence (σ n)) t) ∧
        ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
          |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
          ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
          |(p right).2.2.1| < S.stateRadius ∧
          Tendsto (fun n => additiveAEndpointTuple C A right (sequence (σ n))) atTop
            (𝓝 (p right)) ∧
          Tendsto (fun n => additiveAEndpointTupleSlow
            (additiveAEndpointTuple C A right (sequence (σ n)))) atTop
              (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
          Tendsto (fun n => additiveAEndpointActionState C A right (sequence (σ n)) 0) atTop
            (𝓝 (p right).2.2.1) ∧
          ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
            ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
              ∃ Qr : StableResidualSource B, planSource Qr.library ∧
                ((∃ T : ℝ, 0 ≤ T ∧ Tendsto
                  (fun n => additiveAEndpointActionLength C A right (sequence (σ n))) atTop (𝓝 T)) ∨
                  AdditiveAEndpointLargeControls C A right (sequence ∘ σ) (p right) b B Qr) := by
  obtain ⟨η₀, hη₀, Q, hQ, A, σ, hσ, hA, room, hopen, hanalytic, hidentity,
    hindependent, hall, sources⟩ := middle
  have hcut (n : ℕ) : sequence (σ n) ∈ additiveAMiddleCutDomain C A := (hall n).1.1
  exact ⟨η₀, hη₀, Q, hQ, A, σ, hσ, hA, room, hopen, hanalytic, hidentity, hindependent, hall,
    additiveA_endpoint_normalized_with_sources planSource C working A (by linarith only [hA])
      (sequence ∘ σ) hcut sources⟩

theorem additiveA_middle_endpoint_normalized_concrete_sources :
    type_of% (@additiveA_middle_endpoint_normalized_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)) :=
  @additiveA_middle_endpoint_normalized_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)

theorem additiveA_middle_endpoint_normalized_forward_sources :
    type_of% (@additiveA_middle_endpoint_normalized_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)) :=
  @additiveA_middle_endpoint_normalized_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)

end Hilbert16.RawPackets
