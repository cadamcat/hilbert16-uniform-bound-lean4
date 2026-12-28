import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # The same canonical residual source reconstructs the whole old transfer -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
variable {center : Space (S.ordinaryDimension + S.slow.count + 2)}
variable (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
variable (Q : StableResidualSource B)

theorem additiveAActionResidualArguments_layout (A : ℝ) (x : Space a) :
    Q.room.certificate.layout (additiveAActionResidualArguments C A x) =
      (additiveAActionLength C x - A, additiveAActionState C x (A / additiveAActionLength C x),
        stableResidualParameter (additiveAActionSlowParameters C x) (A / additiveAActionLength C x)) :=
  (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).apply_symm_apply _

/-- The same source selected before the cut reconstructs the actual old
trajectory on the full remaining action interval, in both orientations.
Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_action_residual_solution_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hAT : A ≤ additiveAActionLength C x)
    (hy : additiveAActionResidualArguments C A x ∈ Q.room.kernel.domain) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Q.room.kernel.solution (additiveAActionResidualArguments C A x) t =
        additiveAActionState C x (A / additiveAActionLength C x +
          (1 - A / additiveAActionLength C x) * t) := by
  have hT := (additiveAAction_admitted C hx).2.2
  apply additiveA_action_residual_flow_identity C working b B Q.room.certificate x hx
    (additiveAActionResidualArguments C A x) hy (A / additiveAActionLength C x)
    (div_nonneg hA hT.le) ((div_le_one hT).mpr hAT)
  · rw [additiveAActionResidualArguments_layout C b B Q]
    field_simp [hT.ne']
    <;> ring
  · exact congrArg (fun w => w.2.2) (additiveAActionResidualArguments_layout C b B Q A x)
  · exact congrArg (fun w => w.2.1) (additiveAActionResidualArguments_layout C b B Q A x)

/-- This is the full original independent transfer, not merely the transfer
of a separately selected normalized solution. -/
theorem additiveA_action_residual_transfer_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hAT : A ≤ additiveAActionLength C x)
    (hy : additiveAActionResidualArguments C A x ∈ Q.room.kernel.domain) :
    Q.room.kernel.transfer (additiveAActionResidualArguments C A x) = K.transfer x := by
  have hid := additiveA_action_residual_solution_identity C b B Q working A hA x hx hAT hy
    1 (by constructor <;> norm_num)
  calc Q.room.kernel.transfer (additiveAActionResidualArguments C A x) =
      Q.room.kernel.solution (additiveAActionResidualArguments C A x) 1 :=
        Q.room.kernel.transfer_identity _ hy
    _ = additiveAActionState C x 1 := by simpa only [mul_one, add_sub_cancel] using hid
    _ = K.transfer x := (additiveAActionState_endpoints C hx).2

end Hilbert16.RawPackets
