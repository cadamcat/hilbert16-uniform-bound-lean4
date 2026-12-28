import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointBroadPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointFields
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The same actual endpoint sources in the independent three-stage maps -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

theorem MixedBoundaryLargeEndpointData.zero_rates (T : MixedBoundaryLargeEndpointData F) : MixedBoundedWRateData D.spec :=
  MixedBoundaryLargeSource.endpoint_rates (D := D)

theorem MixedBoundaryLargeEndpointData.endpointPoint_initial (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (outer : Bool) :
    (D.referenceCertificate.layout (T.endpointPoint n outer)).2.2.2.2.1 =
      K.solution (T.originalPoint n) (mixedEndpointTime
        (F.shift (T.originalPoint n)) outer 0) := by
  rw [endpointPoint,MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout]
  rfl

theorem MixedBoundaryLargeEndpointData.stateArguments_actual (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (outer : Bool) :
    mixedIntegerStateArguments D.referenceCertificate (T.fieldRoom outer) T.normalization A (T.endpointPoint n outer)
      (K.solution (T.originalPoint n) (mixedEndpointTime
        (F.shift (T.originalPoint n))
          outer (A/T.endpointClock n outer))) = T.secondaryArguments A n outer := by
  simp only [mixedIntegerStateArguments,secondaryArguments,secondaryState,secondaryTime,
    layerMiddleTime,mul_zero,add_zero]
  rfl

end Hilbert16.RawPackets
