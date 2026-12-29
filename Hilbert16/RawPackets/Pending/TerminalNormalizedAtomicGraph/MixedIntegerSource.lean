import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.ToAdmittedPrimitive
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.OneRateLayers.StableLibrary
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.RawPackets.ConstructiveStablePackets
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
/-! # Canonical one-rate sources for the integer mixed gauge field -/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

structure MixedIntegerSource {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) where
  room : LayerRoom (R.integerSpec N)
  positive : 0 < room.thr
  large : 1 < room.thr
  library : RetestablePrimitiveLibrary (.layer (R.integerSpec N) (room.certificate positive))
  sources : PrimitiveLibraryChartCohortSources library

def MixedIntegerSource.primitive {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} {R : MixedBoundedWFieldRoom S v ξ}
    {N : MixedChargeNormalization S} (Q : MixedIntegerSource R N) :
    AdmittedPrimitive (1+((R.integerSpec N).left.count+
      ((R.integerSpec N).right.count+(1+(R.integerSpec N).ordinaryDimension)))) :=
  Q.room.admitted Q.positive Q.library

end Hilbert16.RawPackets
