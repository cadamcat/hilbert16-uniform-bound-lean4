import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Exact mixed transfer reconstruction after one fixed fast cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- The entire residual flow is the old mixed flow after the fixed cut,
for original independent arguments with admitted residual inputs.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_residual_cut_flow {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    {center : Space (mixedDampedParameterCount S)} (b : MixedDampedSlowField S center)
    (B : StableResidualField b.spec b.spec.parameterCenter) (Q : StableResidualSource B)
    (D : ℝ) (hD : 0 ≤ D) (x : Space a) (hx : x ∈ K.domain) (hDW : D ≤ (C.layout x).2.1)
    (hy : mixedDampedResidualArguments C D x ∈ Q.room.kernel.domain) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Q.room.kernel.solution (mixedDampedResidualArguments C D x) t =
        K.solution x (D / (C.layout x).2.1 + (1 - D / (C.layout x).2.1) * t) := by
  let W := (C.layout x).2.1
  have hW : 0 < W := ((C.admitted x).mp hx).2.1
  have hlayout : Q.room.certificate.layout (mixedDampedResidualArguments C D x) =
      (W - D, K.solution x (D / W), stableResidualParameter (mixedDampedSlowParameters C x) (D / W)) :=
    mixedDampedResidualArguments_layout C D x
  apply mixed_damped_residual_flow_identity C hdamp b B Q.room.certificate x hx
    (mixedDampedResidualArguments C D x) hy (D / W) (div_nonneg hD hW.le)
    ((div_le_one hW).mpr hDW)
  · rw [hlayout]
    change W - D = (1 - D / W) * W
    field_simp [hW.ne'] <;> ring
  · rw [hlayout]
  · rw [hlayout]

/-- The SAME source transfer equals the old mixed endpoint throughout
its independent admitted domain, before any derivative graph is formed.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_residual_transfer_identity {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    {center : Space (mixedDampedParameterCount S)} (b : MixedDampedSlowField S center)
    (B : StableResidualField b.spec b.spec.parameterCenter) (Q : StableResidualSource B)
    (D : ℝ) (hD : 0 ≤ D) (x : Space a) (hx : x ∈ K.domain) (hDW : D ≤ (C.layout x).2.1)
    (hy : mixedDampedResidualArguments C D x ∈ Q.room.kernel.domain) :
    Q.room.kernel.transfer (mixedDampedResidualArguments C D x) = K.transfer x := by
  have heq := mixed_damped_residual_cut_flow C hdamp b B Q D hD x hx hDW hy 1 (by norm_num)
  rw [Q.room.kernel.transfer_identity _ hy, K.transfer_identity x hx]
  convert heq using 2 <;> ring

end Hilbert16.RawPackets
