import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.OneRateLayers.StableLibrary
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.RawPackets.ConstructiveStablePackets
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
/-! # A source-backed canonical kernel for the rectified layer field -/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli

variable {S : LayerSpec} {η : Space S.ordinaryDimension}
  {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}

/-- The numerical room and sources belong to the same selected library. -/
structure LayerRectifiedSource (R : LayerRectifiedFieldRoom S η W V) where
  room : LayerRoom R.spec
  positive : 0 < room.thr
  large : 1 < room.thr
  library : RetestablePrimitiveLibrary (.layer R.spec (room.certificate positive))
  sources : PrimitiveLibraryChartCohortSources library

def LayerRectifiedSource.primitive {R : LayerRectifiedFieldRoom S η W V} (Q : LayerRectifiedSource R) :
    AdmittedPrimitive (1 + (R.spec.left.count + (R.spec.right.count + (1 + R.spec.ordinaryDimension)))) :=
  Q.room.admitted Q.positive Q.library

end Hilbert16.RawPackets
