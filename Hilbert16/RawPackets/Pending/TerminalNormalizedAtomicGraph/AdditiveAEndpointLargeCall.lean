import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # Same-source endpoint normalized chambers and full open flow identities -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def AdditiveAEndpointLargeControls (A : ℝ) (right : Bool) (sequence : ℕ → Space a)
    (p : AdditiveAEndpointTuple S)
    (b : AdditiveAActionStableField S (additiveAEndpointTupleSlow p))
    (B : StableResidualField b.spec (additiveAEndpointTupleSlow p)) (Q : StableResidualSource B) : Prop :=
  ∃ D : ℝ, 0 < D ∧
    ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
      op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
        (0, p.2.2.1, additiveAEndpointTupleSlow p) ∧
      op.value op.center = p.2.2.1 * Real.exp (-D) ∧
      (∀ x ∈ additiveAMiddleCutDomain C A, D ≤ additiveAEndpointActionLength C A right x →
        additiveAEndpointFastArguments C A right x ∈ Metric.ball op.center op.radius →
        op.value (additiveAEndpointFastArguments C A right x) =
          additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x)) ∧
      Tendsto (fun n => additiveAEndpointFastArguments C A right (sequence n)) atTop (𝓝 op.center) ∧
      Nonempty (LargeTerminalCallRoom Q.call
        (fun n => additiveAEndpointOrdinaryResidualArguments C A right D op (sequence n))) ∧
      IsOpen (additiveAEndpointTransferOpenDomain C b B Q A right D op) ∧
      AnalyticOnNhd ℝ (additiveAEndpointOrdinaryResidualArguments C A right D op)
        (additiveAEndpointTransferOpenDomain C b B Q A right D op) ∧
      (∀ x ∈ additiveAEndpointTransferOpenDomain C b B Q A right D op,
        Q.room.kernel.transfer (additiveAEndpointOrdinaryResidualArguments C A right D op x) =
          additiveAEndpointActionState C A right x 1) ∧
      (∀ x ∈ additiveAEndpointTransferOpenDomain C b B Q A right D op, ∀ t ∈ Icc (0 : ℝ) 1,
        Q.room.kernel.solution (additiveAEndpointOrdinaryResidualArguments C A right D op x) t =
          additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x +
            (1 - D / additiveAEndpointActionLength C A right x) * t)) ∧
      ∀ᶠ n in atTop, sequence n ∈ additiveAEndpointTransferOpenDomain C b B Q A right D op

/-- Actual previously constructed endpoint fast controls supply the SAME
source's independent normalized chamber and the whole old endpoint flow
identity on an open independent old domain, without an extra flow premise.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_endpoint_large_normalized_call
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (right : Bool)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (p : AdditiveAEndpointTuple S)
    (b : AdditiveAActionStableField S (additiveAEndpointTupleSlow p))
    (B : StableResidualField b.spec (additiveAEndpointTupleSlow p)) (Q : StableResidualSource B)
    (fast : AdditiveAEndpointFastControls C A right sequence p b B Q) :
    AdditiveAEndpointLargeControls C A right sequence p b B Q := by
  obtain ⟨_, D, hD, op, hcenter, hvalue, hid, hargs, hclock, hparameter, _, hsmall, htail⟩ := fast
  let z := fun n => additiveAEndpointOrdinaryResidualArguments C A right D op (sequence n)
  have hlayout (x : Space a) :
      Q.room.certificate.layout (additiveAEndpointOrdinaryResidualArguments C A right D op x) =
        (additiveAEndpointActionLength C A right x - D, op.value (additiveAEndpointFastArguments C A right x),
          stableResidualParameter (additiveAEndpointSlowParameters C A right x)
            (D / additiveAEndpointActionLength C A right x)) :=
    (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).apply_symm_apply _
  have hclock' : Tendsto (fun n => (Q.room.certificate.layout (z n)).1) atTop atTop := by
    simpa only [z, hlayout] using hclock
  have hinput : Tendsto (fun n => op.value (additiveAEndpointFastArguments C A right (sequence n))) atTop
      (𝓝 (p.2.2.1 * Real.exp (-D))) := by
    rw [← hvalue]
    exact (op.analytic _ (Metric.mem_ball_self (by linarith [op.radius_positive]))).continuousAt.tendsto.comp hargs
  have hinput' : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.1) atTop
      (𝓝 (p.2.2.1 * Real.exp (-D))) := by
    simpa only [z, hlayout] using hinput
  have hparameter' : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.2) atTop
      (𝓝 (stableResidualParameter (additiveAEndpointTupleSlow p) 0)) := by
    simp_rw [z, hlayout]
    exact hparameter
  obtain ⟨room⟩ := stable_residual_independent_room Q z _ hclock' hinput' hparameter' hsmall
  refine ⟨D, hD, op, hcenter, hvalue, hid, hargs, ⟨room⟩,
    additiveAEndpointTransferOpenDomain_open C b B Q A hA right D op,
    (additiveAEndpointOrdinaryResidualArguments_analytic C A hA right D op).mono inter_subset_left,
    ?_, ?_, ?_⟩
  · exact fun x hx => additiveA_endpoint_ordinary_residual_transfer_identity C b B Q working A hA right D hD.le op hid hx
  · exact fun x hx => additiveA_endpoint_ordinary_residual_solution_identity C b B Q working A hA right D hD.le op hid hx
  · filter_upwards [htail] with n hn
    have hf : sequence n ∈ additiveAEndpointFastOpenDomain C A right D op :=
      ⟨⟨admitted n, hn.2.1⟩, hn.1⟩
    refine ⟨hf, ?_⟩
    change additiveAEndpointOrdinaryResidualArguments C A right D op (sequence n) ∈ Q.room.kernel.domain
    rw [additiveAEndpointOrdinaryResidualArguments_eq C A right D op hid hf]
    exact hn.2.2

end Hilbert16.RawPackets
