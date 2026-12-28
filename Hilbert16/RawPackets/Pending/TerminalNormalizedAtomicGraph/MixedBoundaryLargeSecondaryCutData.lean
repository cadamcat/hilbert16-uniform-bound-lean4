import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryStates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # One further fixed cut for both normalized endpoint sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- The source objects precede the cut. Both complete nested middle
paths retain half-state margins and both source calls are actually
admitted, with independent original ordinary parameter copies. -/
structure MixedBoundaryLargeSecondaryCutData (T : MixedBoundaryLargeEndpointData F) where
  cut : ℝ
  positive : 0 < cut
  amplitude_margin : ∀ left, C.amplitude*Real.exp (-cut) < (T.source left).room.amp/2
  profiles : ∀ n left,
    ‖layerProfiles T.normalization.left cut 1
      (mixedPositiveAmplitudes D.spec.left (D.referenceCertificate.layout (T.endpointPoint n left)).2.2.1)‖ < (T.source left).room.amp/2 ∧
    ‖layerProfiles T.normalization.right cut 1
      (mixedPositiveAmplitudes D.spec.right (D.referenceCertificate.layout (T.endpointPoint n left)).2.2.2.1)‖ < (T.source left).room.amp/2
  residual_large : ∀ left, Tendsto (fun n => T.endpointClock n left-2*cut) atTop atTop
  parameters : ∀ left, Tendsto (fun n => mixedIntegerParameter (cut/T.endpointClock n left)
    (mixedBoundedWParameters D.referenceCertificate (T.endpointPoint n left))) atTop
      (𝓝 ((T.fieldRoom left).integerSpec T.normalization).base.parameterCenter)
  states : ∀ᶠ n in atTop, ∀ left, 2*cut < T.endpointClock n left ∧
    ∀ s ∈ Icc (0 : ℝ) 1, |T.secondaryState cut n left s| < (T.source left).room.inRad/2
  admitted : ∀ᶠ n in atTop, ∀ left,
    T.secondaryArguments cut n left ∈ (T.source left).room.kernel.domain

end Hilbert16.RawPackets
