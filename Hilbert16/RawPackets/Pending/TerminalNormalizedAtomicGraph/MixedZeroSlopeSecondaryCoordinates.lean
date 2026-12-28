import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointFlow
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Actual secondary endpoint source arguments on the original paths -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

abbrev MixedZeroSlopeEndpointData.originalPoint (D : MixedZeroSlopeEndpointData U) (n : ℕ) : Space a :=
  sequence (V.subsequence (D.selection.subsequence n))

abbrev MixedZeroSlopeEndpointData.endpointPoint (D : MixedZeroSlopeEndpointData U)
    (n : ℕ) (left : Bool) : Space a :=
  mixedUndampedEndpointArguments C U.cut left (D.originalPoint n)

def MixedZeroSlopeEndpointData.endpointClock (D : MixedZeroSlopeEndpointData U)
    (n : ℕ) (left : Bool) : ℝ := D.normalization.clock (C.layout (D.endpointPoint n left)).1

def MixedZeroSlopeEndpointData.secondaryTime (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (left : Bool) (s : ℝ) : ℝ :=
  mixedEndpointTime (mixedReciprocalCut U.cut (C.layout (D.originalPoint n)).1
    (C.layout (D.originalPoint n)).2.1) left (layerMiddleTime (A/D.endpointClock n left) s)

def MixedZeroSlopeEndpointData.secondaryState (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (left : Bool) (s : ℝ) : ℝ :=
  K.solution (D.originalPoint n) (D.secondaryTime A n left s)-V.center

/-- The middle input is the original path at its nested cut. No value
of the old kernel at an unadmitted reanchored input is used.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def MixedZeroSlopeEndpointData.secondaryArguments (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (left : Bool) : LayerPoint ((D.fieldRoom left).integerSpec D.normalization) :=
  (layerEquiv D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S)).symm
    (D.endpointClock n left-2*A,
      layerProfiles D.normalization.left A 1
        (mixedPositiveAmplitudes S.left (C.layout (D.endpointPoint n left)).2.2.1),
      layerProfiles D.normalization.right A 1
        (mixedPositiveAmplitudes S.right (C.layout (D.endpointPoint n left)).2.2.2.1),
      D.secondaryState A n left 0,
      mixedIntegerParameter (A/D.endpointClock n left) (mixedBoundedWParameters C (D.endpointPoint n left)))

theorem MixedZeroSlopeEndpointData.endpointClock_positive (D : MixedZeroSlopeEndpointData U)
    (n : ℕ) (left : Bool) : 0 < D.endpointClock n left := by
  apply D.normalization.clock_positive
  rw [endpointPoint,mixedUndampedEndpointArguments,mixedDampedEndpointArguments,mixedEndpointArguments_layout]
  apply mul_pos ((C.admitted _).mp (D.selection.admitted n)).1
  exact add_pos (div_pos U.cut_positive ((C.admitted _).mp (D.selection.admitted n)).1)
    (div_pos U.cut_positive ((C.admitted _).mp (D.selection.admitted n)).2.1)

theorem MixedZeroSlopeEndpointData.endpointClock_large (D : MixedZeroSlopeEndpointData U) (left : Bool) :
    Tendsto (fun n => D.endpointClock n left) atTop atTop :=
  D.normalization.clock_large _ (D.large left)

theorem MixedZeroSlopeEndpointData.endpointClock_identity (D : MixedZeroSlopeEndpointData U)
    (n : ℕ) (left : Bool) :
    (C.layout (D.originalPoint n)).1*mixedReciprocalCut U.cut (C.layout (D.originalPoint n)).1
      (C.layout (D.originalPoint n)).2.1 = (D.normalization.scale : ℝ)*D.endpointClock n left := by
  rw [endpointClock,D.normalization.scale_mul_clock,endpointPoint,mixedUndampedEndpointArguments,
    mixedDampedEndpointArguments,mixedEndpointArguments_layout]
  rfl

end Hilbert16.RawPackets
