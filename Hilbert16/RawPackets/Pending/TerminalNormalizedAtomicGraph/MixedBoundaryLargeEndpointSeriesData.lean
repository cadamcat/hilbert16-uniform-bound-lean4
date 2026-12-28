import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Both open endpoint compositions retain their actual sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

def MixedBoundaryLargeSecondaryOperationData.EndpointSeries {T : MixedBoundaryLargeEndpointData F}
    {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B) : Prop :=
  (∀ outer, IsOpen (mixedIntegerSeriesDomain D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
      B.cutData.cut (O.seriesOperations outer)) ∧
    AnalyticOnNhd ℝ (mixedIntegerSeriesTransfer D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
      B.cutData.cut (O.seriesOperations outer))
      (mixedIntegerSeriesDomain D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
        B.cutData.cut (O.seriesOperations outer))) ∧
  (∀ n outer,
    let m := B.subsequence (O.subsequence n)
    let R := T.fieldRoom outer
    let Q := T.source outer
    let A := B.cutData.cut
    let y := T.endpointPoint m outer
    y ∈ mixedIntegerSeriesDomain D.referenceCertificate R T.normalization Q A (O.seriesOperations outer) ∧
    mixedIntegerSeriesLeft D.referenceCertificate T.normalization A y = T.secondaryPieceArguments A m outer true ∧
    mixedIntegerSeriesArguments D.referenceCertificate R T.normalization A (O.seriesOperations outer true) y =
      T.secondaryArguments A m outer ∧
    mixedIntegerSeriesRight D.referenceCertificate R T.normalization Q A (O.seriesOperations outer true) y =
      T.secondaryPieceArguments A m outer false ∧
    mixedIntegerSeriesTransfer D.referenceCertificate R T.normalization Q A (O.seriesOperations outer) y =
      K.solution (T.originalPoint m) (mixedEndpointTime (F.shift (T.originalPoint m)) outer 1)) ∧
  ∀ outer x, x ∈ K.domain → F.shift x < 1/2 →
    F.actualEndpointArguments outer x ∈ mixedIntegerSeriesDomain D.referenceCertificate (T.fieldRoom outer)
      T.normalization (T.source outer) B.cutData.cut (O.seriesOperations outer) →
    mixedIntegerSeriesTransfer D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
      B.cutData.cut (O.seriesOperations outer) (F.actualEndpointArguments outer x) =
        K.solution x (mixedEndpointTime (F.shift x) outer 1)

/-- Both open endpoint compositions use the same actual ordinary
operations, independent sources and fixed cut. Their literal arguments
and identities hold before old independent arguments are tied to a graph.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_boundary_large_endpoint_series {T : MixedBoundaryLargeEndpointData F}
    {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B) :
    O.EndpointSeries := by
  exact ⟨fun outer => ⟨mixedIntegerSeriesDomain_open D.referenceCertificate (T.fieldRoom outer) T.normalization
      (T.source outer) B.cutData.cut (O.seriesOperations outer),
    mixedIntegerSeriesTransfer_analytic D.referenceCertificate (T.fieldRoom outer) T.normalization
      (T.source outer) B.cutData.cut (O.seriesOperations outer)⟩,
    O.series_actual,O.series_original⟩

end Hilbert16.RawPackets
