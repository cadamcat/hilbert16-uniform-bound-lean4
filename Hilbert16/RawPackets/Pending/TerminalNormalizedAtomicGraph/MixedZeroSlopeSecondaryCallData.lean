import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Both admitted endpoint sources on one common subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- Both secondary endpoint calls and the original middle room retain
the same source objects on a common sequence. The original paths give
the full half-state bounds, before an independent chamber is chosen. -/
structure MixedZeroSlopeSecondaryCallData (D : MixedZeroSlopeEndpointData U) where
  cutData : MixedZeroSlopeSecondaryCutData D
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  inputLimit : Bool → ℝ
  input_margin : ∀ left, |inputLimit left| < (D.source left).room.inRad
  input_converges : ∀ left, Tendsto (fun n => D.secondaryState cutData.cut (subsequence n) left 0)
    atTop (𝓝 (inputLimit left))
  middleRoom : LargeTerminalCallRoom U.middleCall
    (fun n => mixedUndampedMiddleAnchor C U.cut D.selection.swapped (D.originalPoint (subsequence n)))
  room : ∀ left, LargeTerminalCallRoom (D.source left).call
    (fun n => D.secondaryArguments cutData.cut (subsequence n) left)
  tail : ∀ n left, 2*cutData.cut < D.endpointClock (subsequence n) left ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      |D.secondaryState cutData.cut (subsequence n) left s| < (D.source left).room.inRad/2) ∧
    D.secondaryArguments cutData.cut (subsequence n) left ∈ (D.source left).room.kernel.domain

end Hilbert16.RawPackets
