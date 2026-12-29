import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastArguments
/-! # One fixed original fast cut admitted to the same residual source -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionResidualArguments (A : ℝ) (x : Space a) :
    Space (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) :=
  (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm
    (additiveAActionLength C x - A, additiveAActionState C x (A / additiveAActionLength C x),
      stableResidualParameter (additiveAActionSlowParameters C x) (A / additiveAActionLength C x))

end Hilbert16.RawPackets
