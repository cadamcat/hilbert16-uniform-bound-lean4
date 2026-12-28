import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointResidualFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # The same endpoint source reconstructs its actual remaining transfer -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
variable {center : Space (S.ordinaryDimension + S.slow.count + 2)}
variable (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
variable (Q : StableResidualSource B)

theorem additiveAEndpointResidualArguments_layout (A : ℝ) (right : Bool) (D : ℝ) (x : Space a) :
    Q.room.certificate.layout (additiveAEndpointResidualArguments C A right D x) =
      (additiveAEndpointActionLength C A right x - D,
        additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x),
        stableResidualParameter (additiveAEndpointSlowParameters C A right x)
          (D / additiveAEndpointActionLength C A right x)) :=
  (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).apply_symm_apply _

/-- The SAME endpoint source, chosen before the fixed fast cut, reconstructs
its actual old endpoint trajectory on the full remaining action interval.
Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_endpoint_residual_solution_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ) (hD : 0 ≤ D)
    (x : Space a) (hx : x ∈ additiveAMiddleCutDomain C A)
    (hDT : D ≤ additiveAEndpointActionLength C A right x)
    (hy : additiveAEndpointResidualArguments C A right D x ∈ Q.room.kernel.domain) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Q.room.kernel.solution (additiveAEndpointResidualArguments C A right D x) t =
        additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x +
          (1 - D / additiveAEndpointActionLength C A right x) * t) := by
  have hT := additiveAEndpointActionLength_positive C A hA right hx
  apply additiveA_endpoint_residual_flow_identity C A hA right working b B Q.room.certificate x hx
    (additiveAEndpointResidualArguments C A right D x) hy (D / additiveAEndpointActionLength C A right x)
    (div_nonneg hD hT.le) ((div_le_one hT).mpr hDT)
  · rw [additiveAEndpointResidualArguments_layout C b B Q]
    field_simp [hT.ne']
    <;> ring
  · exact congrArg (fun w => w.2.2) (additiveAEndpointResidualArguments_layout C b B Q A right D x)
  · exact congrArg (fun w => w.2.1) (additiveAEndpointResidualArguments_layout C b B Q A right D x)

/-- This transfer ends at the actual old endpoint state, preserving the
original input, middle states and old transfer ties for both orientations. -/
theorem additiveA_endpoint_residual_transfer_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ) (hD : 0 ≤ D)
    (x : Space a) (hx : x ∈ additiveAMiddleCutDomain C A)
    (hDT : D ≤ additiveAEndpointActionLength C A right x)
    (hy : additiveAEndpointResidualArguments C A right D x ∈ Q.room.kernel.domain) :
    Q.room.kernel.transfer (additiveAEndpointResidualArguments C A right D x) =
      additiveAEndpointActionState C A right x 1 := by
  have hid := additiveA_endpoint_residual_solution_identity C b B Q working A hA right D hD x hx hDT hy
    1 (by constructor <;> norm_num)
  exact (Q.room.kernel.transfer_identity _ hy).trans
    (by simpa only [mul_one, add_sub_cancel] using hid)

end Hilbert16.RawPackets
