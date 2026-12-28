import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAInitial
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.StableCoordinates
/-! # Original additive action calls with a common open identity and chamber -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- Original finite-ratio large-clock data produce one actual residual
call, its SAME canonical sources and independent clock chamber, together
with the full transfer identity on an open old argument domain. Every
ordinary initial argument converges inside its fixed analytic operation.
Source: 10-terminal.tex:333–347,890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem additiveA_action_forward_large_normalized_call {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (center : Space (S.ordinaryDimension + S.slow.count + 2))
        (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
        (Q : StableResidualSource B) (A : ℝ),
        PrimitiveLibraryForwardPlanSources Q.library ∧ 0 < A ∧
        ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
          (∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
            additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
            op.value (additiveAActionFastArguments C x) =
              additiveAActionState C x (A / additiveAActionLength C x)) ∧
          Tendsto (fun n => additiveAActionFastArguments C (sequence (σ n))) atTop (𝓝 op.center) ∧
          Nonempty (LargeTerminalCallRoom Q.call
            (fun n => additiveAActionOrdinaryResidualArguments C A op (sequence (σ n)))) ∧
          IsOpen (additiveAActionTransferOpenDomain C b B Q A op) ∧
          AnalyticOnNhd ℝ (additiveAActionOrdinaryResidualArguments C A op)
            (additiveAActionTransferOpenDomain C b B Q A op) ∧
          (∀ x ∈ additiveAActionTransferOpenDomain C b B Q A op,
            K.transfer x = Q.room.kernel.transfer (additiveAActionOrdinaryResidualArguments C A op x)) ∧
          ∀ᶠ n in atTop, sequence (σ n) ∈ additiveAActionTransferOpenDomain C b B Q A op := by
  obtain ⟨σ, hσ, p, _, _, b, B, Q, hQ, A, hA, op, _, hvalue, hid, hargs, hclock, hparameter,
    hstate, hsmall, htail⟩ :=
      additiveA_action_forward_initial_source C working sequence admitted large ratio hratio
  let z := fun n => additiveAActionOrdinaryResidualArguments C A op (sequence (σ n))
  have hlayout (x : Space a) :
      Q.room.certificate.layout (additiveAActionOrdinaryResidualArguments C A op x) =
        (additiveAActionLength C x - A, op.value (additiveAActionFastArguments C x),
          stableResidualParameter (additiveAActionSlowParameters C x) (A / additiveAActionLength C x)) :=
    (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).apply_symm_apply _
  have hclock' : Tendsto (fun n => (Q.room.certificate.layout (z n)).1) atTop atTop := by
    simpa only [z, hlayout] using hclock
  have hinput : Tendsto (fun n => op.value (additiveAActionFastArguments C (sequence (σ n)))) atTop
      (𝓝 (p.2.2.1 * Real.exp (-A))) := by
    rw [← hvalue]
    exact (op.analytic _ (Metric.mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hargs
  have hinput' : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.1) atTop
      (𝓝 (p.2.2.1 * Real.exp (-A))) := by
    simpa only [z, hlayout] using hinput
  have hparameter' : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.2) atTop
      (𝓝 (stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0)) := by
    simp_rw [z, hlayout]
    exact hparameter
  obtain ⟨room⟩ := stable_residual_independent_room Q z _ hclock' hinput' hparameter' hsmall
  refine ⟨σ, hσ, _, b, B, Q, A, hQ, hA, op, hid, hargs, ⟨room⟩,
    additiveAActionTransferOpenDomain_open C b B Q A op,
    (additiveAActionOrdinaryResidualArguments_analytic C A op).mono inter_subset_left, ?_, ?_⟩
  · intro x hx
    exact (additiveA_action_ordinary_residual_transfer_identity C b B Q working A hA.le op hid hx).symm
  · filter_upwards [htail] with n hn
    have hf : sequence (σ n) ∈ additiveAActionFastOpenDomain C A op :=
      ⟨⟨admitted (σ n), hn.2.1⟩, hn.1⟩
    refine ⟨hf, ?_⟩
    change additiveAActionOrdinaryResidualArguments C A op (sequence (σ n)) ∈ Q.room.kernel.domain
    rw [additiveAActionOrdinaryResidualArguments_eq C A op hid hf]
    exact hn.2.2

theorem additiveA_action_concrete_large_normalized_call {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (center : Space (S.ordinaryDimension + S.slow.count + 2))
        (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
        (Q : StableResidualSource B) (A : ℝ),
        PrimitiveLibraryConcretePlanSources Q.library ∧ 0 < A ∧
        ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
          (∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
            additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
            op.value (additiveAActionFastArguments C x) =
              additiveAActionState C x (A / additiveAActionLength C x)) ∧
          Tendsto (fun n => additiveAActionFastArguments C (sequence (σ n))) atTop (𝓝 op.center) ∧
          Nonempty (LargeTerminalCallRoom Q.call
            (fun n => additiveAActionOrdinaryResidualArguments C A op (sequence (σ n)))) ∧
          IsOpen (additiveAActionTransferOpenDomain C b B Q A op) ∧
          AnalyticOnNhd ℝ (additiveAActionOrdinaryResidualArguments C A op)
            (additiveAActionTransferOpenDomain C b B Q A op) ∧
          (∀ x ∈ additiveAActionTransferOpenDomain C b B Q A op,
            K.transfer x = Q.room.kernel.transfer (additiveAActionOrdinaryResidualArguments C A op x)) ∧
          ∀ᶠ n in atTop, sequence (σ n) ∈ additiveAActionTransferOpenDomain C b B Q A op := by
  obtain ⟨σ, hσ, center, b, B, Q, A, hQ, hrest⟩ :=
    additiveA_action_forward_large_normalized_call C working sequence admitted large ratio hratio
  exact ⟨σ, hσ, center, b, B, Q, A, hQ.concretePlans, hrest⟩

end Hilbert16.RawPackets
