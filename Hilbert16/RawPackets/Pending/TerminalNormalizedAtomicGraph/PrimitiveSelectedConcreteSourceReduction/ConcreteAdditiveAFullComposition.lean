import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompleteKernelGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleChamber
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleEndpointComplete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleEndpointInitial
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleEndpointNormalized
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddlePackedReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plans on the full additive composition

The open composed formula uses the pieces already chosen. The middle
library and each large residual library keep their concrete plans.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

theorem additiveA_original_full_composition_with_sources (C : AdditiveACertificate K S)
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
                  (AdditiveAEndpointFiniteControls C A right (sequence ∘ σ) (p right) ∨
                    AdditiveAEndpointLargeControls C A right (sequence ∘ σ) (p right) b B Qr)) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      planSource Q.library ∧
      ∃ (A : ℝ) (σ : ℕ → ℕ) (P : Bool → AdditiveAEndpointPiece S), StrictMono σ ∧ 8 < A ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => additiveAMiddleArguments C Q A (sequence (σ n))
            (additiveAMiddleInput C A (sequence (σ n))))) ∧
        (∀ n, sequence (σ n) ∈ additiveAMiddleCommonDomain C Q A ∧
          |additiveAMiddleInput C A (sequence (σ n))| < Q.room.amp / 2 ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            Q.room.kernel.solution (additiveAMiddleArguments C Q A (sequence (σ n))
              (additiveAMiddleInput C A (sequence (σ n)))) t =
                additiveAMiddleState C A (sequence (σ n)) t) ∧
        (∀ right, (P right).Realizes C A right (sequence ∘ σ)) ∧
        (∀ right, match P right with
          | .finite _ => True
          | .large _ _ _ Qr _ _ => planSource Qr.library) ∧
        AdditiveAFullCompositionAt C Q A (sequence ∘ σ) := by
  obtain ⟨η₀, hη₀, Q, hQ, A, σ, hσ, hA, room, _, _, _, _, hall, sources⟩ := middle
  obtain ⟨P, hReal, hPlan⟩ := additiveA_endpoint_pieces_with_sources planSource C A (sequence ∘ σ) sources
  have hAone : 1 < A := by linarith only [hA]
  obtain ⟨hi, ha, hm, ht⟩ := additiveA_composition_analytic C Q A hAone P (sequence ∘ σ) hReal
  refine ⟨η₀, hη₀, Q, hQ, A, σ, P, hσ, hA, room, hall, hReal, hPlan, ?_⟩
  refine ⟨P, hReal, additiveACompositionDomain_open C Q A hAone P, hi, ha, hm, ht,
    additiveACompositionDomain_tail C Q A P (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1), ?_, ?_⟩
  · exact fun x hx => additiveA_full_composition C Q A hAone P (sequence ∘ σ) hReal hx
  · exact fun word x hx => additiveA_composition_old_jets C Q A hAone P (sequence ∘ σ) hReal word hx

theorem additiveA_original_full_concrete_composition :
    type_of% (@additiveA_original_full_composition_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)) :=
  @additiveA_original_full_composition_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)

theorem additiveA_original_full_forward_composition :
    type_of% (@additiveA_original_full_composition_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)) :=
  @additiveA_original_full_composition_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)

def additiveA_remaining_full_concrete {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) /
      (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop)
    (selected : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n))
        atTop (𝓝 q)) := by
  exact additiveA_original_full_concrete_composition C sequence
    (additiveA_middle_endpoint_complete_concrete_sources C working sequence
      (additiveA_middle_endpoint_normalized_concrete_sources C working sequence
        (additiveA_middle_endpoint_initial_concrete_sources C working sequence
          (additiveA_middle_endpoint_concrete_sources C working sequence
            (additiveA_remaining_middle_chamber C working sequence admitted limit converges ratio selected)))))

def additiveA_remaining_full_forward {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) /
      (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop)
    (selected : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n))
        atTop (𝓝 q)) := by
  exact additiveA_original_full_forward_composition C sequence
    (additiveA_middle_endpoint_complete_forward_sources C working sequence
      (additiveA_middle_endpoint_normalized_forward_sources C working sequence
        (additiveA_middle_endpoint_initial_forward_sources C working sequence
          (additiveA_middle_endpoint_forward_sources C working sequence
            (additiveA_remaining_forward_middle_chamber C working sequence admitted limit converges ratio selected)))))

#print axioms additiveA_remaining_full_forward

end Hilbert16.RawPackets
