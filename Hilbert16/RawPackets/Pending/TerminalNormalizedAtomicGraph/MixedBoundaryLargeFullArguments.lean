import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
/-! # Independent seven-stage arguments on the same three actual sources -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def endpointDomain (outer : Bool) : Set (MixedPoint D.spec) :=
  mixedIntegerSeriesDomain D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    B.cutData.cut (O.seriesOperations outer)

def endpointTransfer (outer : Bool) (y : MixedPoint D.spec) : ℝ :=
  mixedIntegerSeriesTransfer D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    B.cutData.cut (O.seriesOperations outer) y

def fullFirstValue (x : Space a) : ℝ := O.endpointTransfer true (F.leftArguments x)

def fullMiddleArguments (x : Space a) : MixedPoint D.spec :=
  F.stateArguments x (O.fullFirstValue x)

def fullMiddleValue (x : Space a) : ℝ := F.source.room.kernel.transfer (O.fullMiddleArguments x)

def fullRightArguments (x : Space a) : MixedPoint D.spec :=
  F.endpointArguments false x (O.fullMiddleValue x)

def fullTransfer (x : Space a) : ℝ := O.endpointTransfer false (O.fullRightArguments x)

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
