import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointBroadPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Endpoint composition identities on every original independent input -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- Each endpoint composition agrees with the old independent flow on
its open sequential domain, with no admission assumption for a numerical
reference kernel or an old reanchored endpoint.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedBoundaryLargeSecondaryOperationData.series_original {T : MixedBoundaryLargeEndpointData F}
    {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B)
    (outer : Bool) (x : Space a) (hx : x ∈ K.domain) (hcut : F.shift x < 1/2)
    (hnew : F.actualEndpointArguments outer x ∈
      mixedIntegerSeriesDomain D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
        B.cutData.cut (O.seriesOperations outer)) :
    mixedIntegerSeriesTransfer D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
      B.cutData.cut (O.seriesOperations outer) (F.actualEndpointArguments outer x) =
      K.solution x (mixedEndpointTime (F.shift x) outer 1) := by
  obtain ⟨hL,hW,he,hh,hη,hi,hd,hs⟩ := F.endpoint_broad_path outer hx (hcut.le.trans (by norm_num))
  exact mixed_integer_series_path_identity D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    T.zero_rates rfl B.cutData.cut B.cutData.positive.le (fun inner => O.operation (outer,inner))
    (F.actualEndpointArguments outer x) hW he hh hη
    (fun t => K.solution x (mixedEndpointTime (F.shift x) outer t)) hi hd hs hnew

end Hilbert16.RawPackets
