import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Both normalized secondary calls retain the original middle room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

def MixedBoundaryLargeEndpointData.SelectedMiddleRoom (T : MixedBoundaryLargeEndpointData F)
    (σ : ℕ → ℕ) :=
  LargeTerminalCallRoom F.middleCall (fun n => F.middleAnchor (T.originalPoint (σ n)))

def MixedBoundaryLargeEndpointData.SelectedSecondaryRooms (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (σ : ℕ → ℕ) :=
  ∀ left : Bool, LargeTerminalCallRoom (T.source left).call (fun n => T.secondaryArguments A (σ n) left)

def MixedBoundaryLargeEndpointData.SelectedSecondaryTail (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (σ : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (left : Bool), 2*A < T.endpointClock (σ n) left ∧
    (∀ s ∈ Icc (0 : ℝ) 1, |T.secondaryState A (σ n) left s| < (T.source left).room.inRad/2) ∧
    T.secondaryArguments A (σ n) left ∈ (T.source left).room.kernel.domain

/-- Both secondary endpoint calls and the original middle room retain
the same source objects on a common sequence. The original paths give
the full half-state bounds, before an independent chamber is chosen. -/
structure MixedBoundaryLargeSecondaryCallData (T : MixedBoundaryLargeEndpointData F) where
  cutData : MixedBoundaryLargeSecondaryCutData T
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  inputLimit : Bool → ℝ
  input_margin : ∀ left : Bool, |inputLimit left| < (T.source left).room.inRad
  input_converges : ∀ left : Bool, Tendsto (fun n => T.secondaryState cutData.cut (subsequence n) left 0)
    atTop (𝓝 (inputLimit left))
  middleRoom : T.SelectedMiddleRoom subsequence
  room_family : Nonempty (T.SelectedSecondaryRooms cutData.cut subsequence)
  tail : T.SelectedSecondaryTail cutData.cut subsequence

def MixedBoundaryLargeSecondaryCallData.room {T : MixedBoundaryLargeEndpointData F}
    (B : MixedBoundaryLargeSecondaryCallData T) :
    T.SelectedSecondaryRooms B.cutData.cut B.subsequence := Classical.choice B.room_family

end Hilbert16.RawPackets
