import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
/-! # Admission into the same residual source after a mixed fast cut -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def mixedDampedResidualArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (D : ℝ) (x : Space a) :
    Space ((mixedDampedParameterCount S + 1) + 1 + 1) :=
  (stableLayout (mixedDampedParameterCount S + 1)).symm
    ((C.layout x).2.1 - D, K.solution x (D / (C.layout x).2.1),
      stableResidualParameter (mixedDampedSlowParameters C x) (D / (C.layout x).2.1))

theorem mixedDampedResidualArguments_layout {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (D : ℝ) (x : Space a) :
    stableLayout (mixedDampedParameterCount S + 1) (mixedDampedResidualArguments C D x) =
      ((C.layout x).2.1 - D, K.solution x (D / (C.layout x).2.1),
        stableResidualParameter (mixedDampedSlowParameters C x) (D / (C.layout x).2.1)) :=
  (stableLayout _).apply_symm_apply _

end Hilbert16.RawPackets
