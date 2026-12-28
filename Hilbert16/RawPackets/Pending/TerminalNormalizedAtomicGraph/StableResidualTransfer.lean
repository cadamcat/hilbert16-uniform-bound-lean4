import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # Stable transfer reconstruction on the original independent domain -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- The actual new kernel transfer reconstructs the old endpoint. The
bounded initial segment is retained as an ordinary analytic operation in
the separate construction of its graph.
Source: 10-terminal.tex:890–945,973–1029; 07-regular.tex:41–45. -/
theorem stable_residual_transfer_identity {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) {η : Space S.ordinaryDimension}
    (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ) (hA : 0 ≤ A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : A ≤ (C.layout x).1)
    (hy : stableResidualArguments C A x ∈ Q.room.kernel.domain) :
    Q.room.kernel.transfer (stableResidualArguments C A x) = K.transfer x := by
  let q := (C.layout x).1
  have hq : 0 < q := C.threshold_positive.trans ((C.admitted x).mp hx).1
  have hlayout : Q.room.certificate.layout (stableResidualArguments C A x) =
      (q - A, K.solution x (A / q), stableResidualParameter (C.layout x).2.2 (A / q)) :=
    (stableLayout (S.ordinaryDimension + 1)).apply_symm_apply _
  have heq := stable_residual_flow_identity C b Q.room.certificate x hx
    (stableResidualArguments C A x) hy (A / q) (div_nonneg hA hq.le)
    ((div_le_one hq).mpr hAq)
    (by
      rw [hlayout]
      change q - A = (1 - A / q) * q
      field_simp [hq.ne'] <;> ring)
    (by rw [hlayout]) (by rw [hlayout]) 1 (by norm_num)
  rw [Q.room.kernel.transfer_identity _ hy, K.transfer_identity x hx]
  convert heq using 2 <;> ring

end Hilbert16.RawPackets
