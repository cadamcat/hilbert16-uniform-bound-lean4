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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointResidualTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # Open independent old arguments for actual endpoint residual flows -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointOrdinaryResidualArguments (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) (x : Space a) :
    Space (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) :=
  (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm
    (additiveAEndpointActionLength C A right x - D, op.value (additiveAEndpointFastArguments C A right x),
      stableResidualParameter (additiveAEndpointSlowParameters C A right x)
        (D / additiveAEndpointActionLength C A right x))

theorem additiveAEndpointOrdinaryResidualArguments_analytic (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    AnalyticOnNhd ℝ (additiveAEndpointOrdinaryResidualArguments C A right D op)
      (additiveAEndpointFastOpenDomain C A right D op) := by
  intro x hx
  have hT := additiveAEndpointActionLength_analytic C A hA right x hx.1.1
  have hs := additiveAEndpointSlowParameters_analytic C A hA right x hx.1.1
  have hθ : AnalyticAt ℝ (fun x => D / additiveAEndpointActionLength C A right x) x :=
    analyticAt_const.div hT (additiveAEndpointActionLength_positive C A hA right hx.1.1).ne'
  have hp : AnalyticAt ℝ (fun x => stableResidualParameter
      (additiveAEndpointSlowParameters C A right x) (D / additiveAEndpointActionLength C A right x)) x := by
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [stableResidualParameter, Fin.append_left]
      exact ((ContinuousLinearMap.proj i : Space (S.ordinaryDimension + S.slow.count + 2) →L[ℝ] ℝ).analyticAt _).comp hs
    · simp only [stableResidualParameter, Fin.append_right]
      exact hθ
  have hv := (op.analytic _ (Metric.ball_subset_ball (by linarith [op.radius_positive]) hx.1.2)).comp
    (additiveAEndpointFastArguments_analytic C A hA right x hx.1.1)
  exact ((stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm.toContinuousLinearMap.analyticAt _).comp
    ((hT.sub analyticAt_const).prod (hv.prod hp))

theorem additiveAEndpointOrdinaryResidualArguments_eq (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (identity : ∀ x ∈ additiveAMiddleCutDomain C A, D ≤ additiveAEndpointActionLength C A right x →
      additiveAEndpointFastArguments C A right x ∈ Metric.ball op.center op.radius →
      op.value (additiveAEndpointFastArguments C A right x) =
        additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x))
    {x : Space a} (hx : x ∈ additiveAEndpointFastOpenDomain C A right D op) :
    additiveAEndpointOrdinaryResidualArguments C A right D op x =
      additiveAEndpointResidualArguments C A right D x := by
  unfold additiveAEndpointOrdinaryResidualArguments additiveAEndpointResidualArguments
  rw [identity x hx.1.1 hx.2.le hx.1.2]

variable {center : Space (S.ordinaryDimension + S.slow.count + 2)}
variable (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
variable (Q : StableResidualSource B)

def additiveAEndpointTransferOpenDomain (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) : Set (Space a) :=
  additiveAEndpointFastOpenDomain C A right D op ∩
    additiveAEndpointOrdinaryResidualArguments C A right D op ⁻¹' Q.room.kernel.domain

theorem additiveAEndpointTransferOpenDomain_open (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    IsOpen (additiveAEndpointTransferOpenDomain C b B Q A right D op) := by
  have ha : ContinuousOn (additiveAEndpointOrdinaryResidualArguments C A right D op)
      (additiveAEndpointFastOpenDomain C A right D op) := fun x hx =>
    (additiveAEndpointOrdinaryResidualArguments_analytic C A hA right D op x hx).continuousAt.continuousWithinAt
  exact ha.isOpen_inter_preimage (additiveAEndpointFastOpenDomain_open C A hA right D op) Q.room.kernel.domain_open

/-- The ordinary initial operation and SAME residual source reconstruct the
whole old endpoint trajectory on an OPEN independent old argument domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem additiveA_endpoint_ordinary_residual_solution_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ) (hD : 0 ≤ D)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (identity : ∀ x ∈ additiveAMiddleCutDomain C A, D ≤ additiveAEndpointActionLength C A right x →
      additiveAEndpointFastArguments C A right x ∈ Metric.ball op.center op.radius →
      op.value (additiveAEndpointFastArguments C A right x) =
        additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x))
    {x : Space a} (hx : x ∈ additiveAEndpointTransferOpenDomain C b B Q A right D op) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Q.room.kernel.solution (additiveAEndpointOrdinaryResidualArguments C A right D op x) t =
        additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x +
          (1 - D / additiveAEndpointActionLength C A right x) * t) := by
  have heq := additiveAEndpointOrdinaryResidualArguments_eq C A right D op identity hx.1
  have hy : additiveAEndpointResidualArguments C A right D x ∈ Q.room.kernel.domain := by
    rw [← heq]
    exact hx.2
  rw [heq]
  exact additiveA_endpoint_residual_solution_identity C b B Q working A hA right D hD x hx.1.1.1 hx.1.2.le hy

/-- Its final state is the actual original endpoint boundary state, so the
identity can be differentiated before any physical graph substitution. -/
theorem additiveA_endpoint_ordinary_residual_transfer_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ) (hD : 0 ≤ D)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (identity : ∀ x ∈ additiveAMiddleCutDomain C A, D ≤ additiveAEndpointActionLength C A right x →
      additiveAEndpointFastArguments C A right x ∈ Metric.ball op.center op.radius →
      op.value (additiveAEndpointFastArguments C A right x) =
        additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x))
    {x : Space a} (hx : x ∈ additiveAEndpointTransferOpenDomain C b B Q A right D op) :
    Q.room.kernel.transfer (additiveAEndpointOrdinaryResidualArguments C A right D op x) =
      additiveAEndpointActionState C A right x 1 := by
  have hid := additiveA_endpoint_ordinary_residual_solution_identity C b B Q working A hA right D hD op identity hx
    1 (by constructor <;> norm_num)
  exact (Q.room.kernel.transfer_identity _ hx.2).trans
    (by simpa only [mul_one, add_sub_cancel] using hid)

end Hilbert16.RawPackets
