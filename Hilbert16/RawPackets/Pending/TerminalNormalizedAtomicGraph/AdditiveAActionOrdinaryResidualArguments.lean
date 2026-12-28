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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # Analytic independent old arguments of the actual residual call -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionOrdinaryResidualArguments (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) (x : Space a) :
    Space (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) :=
  (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm
    (additiveAActionLength C x - A, op.value (additiveAActionFastArguments C x),
      stableResidualParameter (additiveAActionSlowParameters C x) (A / additiveAActionLength C x))

/-- All old arguments remain independent when the ordinary initial
operation is inserted into the residual call. -/
theorem additiveAActionOrdinaryResidualArguments_analytic (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    AnalyticOnNhd ℝ (additiveAActionOrdinaryResidualArguments C A op)
      (additiveAActionFastOpenDomain C A op) := by
  intro x hx
  have hT := additiveAActionLength_analytic C x
  have hs := additiveAActionSlowParameters_analytic C x hx.1.1
  have hθ : AnalyticAt ℝ (fun x => A / additiveAActionLength C x) x :=
    analyticAt_const.div hT (additiveAAction_admitted C hx.1.1).2.2.ne'
  have hp : AnalyticAt ℝ (fun x => stableResidualParameter
      (additiveAActionSlowParameters C x) (A / additiveAActionLength C x)) x := by
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [stableResidualParameter, Fin.append_left]
      exact ((ContinuousLinearMap.proj i : Space (S.ordinaryDimension + S.slow.count + 2) →L[ℝ] ℝ).analyticAt _).comp hs
    · simp only [stableResidualParameter, Fin.append_right]
      exact hθ
  have hv := (op.analytic _ (Metric.ball_subset_ball (by linarith [op.radius_positive]) hx.1.2)).comp
    (additiveAActionFastArguments_analytic C x hx.1.1)
  exact ((stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm.toContinuousLinearMap.analyticAt _).comp ((hT.sub analyticAt_const).prod (hv.prod hp))

theorem additiveAActionOrdinaryResidualArguments_eq (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (identity : ∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
      additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
      op.value (additiveAActionFastArguments C x) = additiveAActionState C x (A / additiveAActionLength C x))
    {x : Space a} (hx : x ∈ additiveAActionFastOpenDomain C A op) :
    additiveAActionOrdinaryResidualArguments C A op x = additiveAActionResidualArguments C A x := by
  unfold additiveAActionOrdinaryResidualArguments additiveAActionResidualArguments
  rw [identity x hx.1.1 hx.2.le hx.1.2]

variable {center : Space (S.ordinaryDimension + S.slow.count + 2)}
variable (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
variable (Q : StableResidualSource B)

def additiveAActionTransferOpenDomain (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) : Set (Space a) :=
  additiveAActionFastOpenDomain C A op ∩
    additiveAActionOrdinaryResidualArguments C A op ⁻¹' Q.room.kernel.domain

theorem additiveAActionTransferOpenDomain_open (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    IsOpen (additiveAActionTransferOpenDomain C b B Q A op) := by
  have ha : ContinuousOn (additiveAActionOrdinaryResidualArguments C A op)
      (additiveAActionFastOpenDomain C A op) := fun x hx =>
    (additiveAActionOrdinaryResidualArguments_analytic C A op x hx).continuousAt.continuousWithinAt
  exact ha.isOpen_inter_preimage (additiveAActionFastOpenDomain_open C A op) Q.room.kernel.domain_open

/-- The full old transfer is exactly the SAME source transfer on a common
open domain in every original independent argument. Finite old derivatives
can therefore be taken before any physical graph substitution.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem additiveA_action_ordinary_residual_transfer_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 0 ≤ A)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (identity : ∀ x ∈ K.domain, A ≤ additiveAActionLength C x →
      additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius →
      op.value (additiveAActionFastArguments C x) = additiveAActionState C x (A / additiveAActionLength C x))
    {x : Space a} (hx : x ∈ additiveAActionTransferOpenDomain C b B Q A op) :
    Q.room.kernel.transfer (additiveAActionOrdinaryResidualArguments C A op x) = K.transfer x := by
  have heq := additiveAActionOrdinaryResidualArguments_eq C A op identity hx.1
  have hy : additiveAActionResidualArguments C A x ∈ Q.room.kernel.domain := by
    rw [← heq]
    exact hx.2
  rw [heq]
  exact additiveA_action_residual_transfer_identity C b B Q working A hA x hx.1.1.1 hx.1.2.le hy

end Hilbert16.RawPackets
