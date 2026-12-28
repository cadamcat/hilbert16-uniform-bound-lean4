import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryStates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # One fixed secondary cut for both previously constructed endpoint sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- The source objects precede the cut. Both complete nested middle
paths retain half-state margins and both source calls are actually
admitted, with independent original ordinary parameter copies. -/
structure MixedZeroSlopeSecondaryCutData (D : MixedZeroSlopeEndpointData U) where
  cut : ℝ
  positive : 0 < cut
  amplitude_margin : ∀ left, C.amplitude*Real.exp (-cut) < (D.source left).room.amp/2
  profiles : ∀ n left,
    ‖layerProfiles D.normalization.left cut 1
      (mixedPositiveAmplitudes S.left (C.layout (D.endpointPoint n left)).2.2.1)‖ < (D.source left).room.amp/2 ∧
    ‖layerProfiles D.normalization.right cut 1
      (mixedPositiveAmplitudes S.right (C.layout (D.endpointPoint n left)).2.2.2.1)‖ < (D.source left).room.amp/2
  residual_large : ∀ left, Tendsto (fun n => D.endpointClock n left-2*cut) atTop atTop
  parameters : ∀ left, Tendsto (fun n => mixedIntegerParameter (cut/D.endpointClock n left)
    (mixedBoundedWParameters C (D.endpointPoint n left))) atTop
      (𝓝 ((D.fieldRoom left).integerSpec D.normalization).base.parameterCenter)
  states : ∀ᶠ n in atTop, ∀ left, 2*cut < D.endpointClock n left ∧
    ∀ s ∈ Icc (0 : ℝ) 1, |D.secondaryState cut n left s| < (D.source left).room.inRad/2
  admitted : ∀ᶠ n in atTop, ∀ left,
    D.secondaryArguments cut n left ∈ (D.source left).room.kernel.domain

end Hilbert16.RawPackets
