import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual nested source arguments in the normalized original endpoint paths -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

abbrev MixedBoundaryLargeEndpointData.originalPoint (T : MixedBoundaryLargeEndpointData F) (n : ℕ) : Space a :=
  sequence (F.index (T.selection.subsequence n))

abbrev MixedBoundaryLargeEndpointData.endpointPoint (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) : MixedPoint D.spec :=
  F.actualEndpointArguments left (T.originalPoint n)

def MixedBoundaryLargeEndpointData.endpointClock (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) : ℝ := T.normalization.clock (D.referenceCertificate.layout (T.endpointPoint n left)).1

def MixedBoundaryLargeEndpointData.secondaryTime (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (left : Bool) (s : ℝ) : ℝ :=
  mixedEndpointTime (F.shift (T.originalPoint n)) left (layerMiddleTime (A/T.endpointClock n left) s)

def MixedBoundaryLargeEndpointData.secondaryState (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (left : Bool) (s : ℝ) : ℝ :=
  K.solution (T.originalPoint n) (T.secondaryTime A n left s)-F.interior.center

/-- The middle input is the original path at its nested cut. No value
of the old kernel at an unadmitted reanchored input is used.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
def MixedBoundaryLargeEndpointData.secondaryArguments (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (left : Bool) : LayerPoint ((T.fieldRoom left).integerSpec T.normalization) :=
  (layerEquiv T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec)).symm
    (T.endpointClock n left-2*A,
      layerProfiles T.normalization.left A 1
        (mixedPositiveAmplitudes D.spec.left (D.referenceCertificate.layout (T.endpointPoint n left)).2.2.1),
      layerProfiles T.normalization.right A 1
        (mixedPositiveAmplitudes D.spec.right (D.referenceCertificate.layout (T.endpointPoint n left)).2.2.2.1),
      T.secondaryState A n left 0,
      mixedIntegerParameter (A/T.endpointClock n left) (mixedBoundedWParameters D.referenceCertificate (T.endpointPoint n left)))

theorem MixedBoundaryLargeEndpointData.endpointClock_positive (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) : 0 < T.endpointClock n left := by
  exact T.normalization.clock_positive (T.endpointLength_positive n left)

theorem MixedBoundaryLargeEndpointData.endpointClock_large (T : MixedBoundaryLargeEndpointData F) (left : Bool) :
    Tendsto (fun n => T.endpointClock n left) atTop atTop :=
  T.normalization.clock_large _ (T.large left)

theorem MixedBoundaryLargeEndpointData.endpointClock_identity (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) :
    (D.arguments (T.originalPoint n)).1*F.shift (T.originalPoint n) =
      (T.normalization.scale : ℝ)*T.endpointClock n left := by
  rw [endpointClock,T.normalization.scale_mul_clock,endpointPoint,
    MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout]
  rfl

end Hilbert16.RawPackets
