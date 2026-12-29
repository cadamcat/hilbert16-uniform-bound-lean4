import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointBroadPath
/-! # The same actual endpoint sources in the independent three-stage maps -/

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
