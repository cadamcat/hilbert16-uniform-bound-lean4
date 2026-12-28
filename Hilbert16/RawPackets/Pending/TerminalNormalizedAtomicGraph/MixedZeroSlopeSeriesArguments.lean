import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointBroadPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # The same actual endpoint sources in the independent three-stage maps -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

theorem MixedZeroSlopeEndpointData.zero_rates (D : MixedZeroSlopeEndpointData U) : MixedBoundedWRateData S :=
  mixed_zero_ratio_actual_rates C (fun n => D.originalPoint n) D.selection.admitted
    (U.ratio_limit.comp D.selection.strictMono.tendsto_atTop)

theorem MixedZeroSlopeEndpointData.endpointPoint_initial (D : MixedZeroSlopeEndpointData U)
    (n : ℕ) (outer : Bool) :
    (C.layout (D.endpointPoint n outer)).2.2.2.2.1 =
      K.solution (D.originalPoint n) (mixedEndpointTime
        (mixedReciprocalCut U.cut (C.layout (D.originalPoint n)).1 (C.layout (D.originalPoint n)).2.1) outer 0) := by
  rw [endpointPoint,mixedUndampedEndpointArguments,mixedDampedEndpointArguments,mixedEndpointArguments_layout]
  rfl

theorem MixedZeroSlopeEndpointData.stateArguments_actual (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (outer : Bool) :
    mixedIntegerStateArguments C (D.fieldRoom outer) D.normalization A (D.endpointPoint n outer)
      (K.solution (D.originalPoint n) (mixedEndpointTime
        (mixedReciprocalCut U.cut (C.layout (D.originalPoint n)).1 (C.layout (D.originalPoint n)).2.1)
          outer (A/D.endpointClock n outer))) = D.secondaryArguments A n outer := by
  simp only [mixedIntegerStateArguments,secondaryArguments,secondaryState,secondaryTime,
    layerMiddleTime,mul_zero,add_zero]
  rfl

end Hilbert16.RawPackets
