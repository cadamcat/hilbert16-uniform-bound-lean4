import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesOriginal
import Hilbert16.TerminalAnnuli.LayerField
/-! # Independent open endpoint compositions on the same actual sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

def MixedZeroSlopeSecondaryOperationData.EndpointSeries {D : MixedZeroSlopeEndpointData U}
    {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T) : Prop :=
  (∀ outer, IsOpen (mixedIntegerSeriesDomain C (D.fieldRoom outer) D.normalization (D.source outer)
      T.cutData.cut (O.seriesOperations outer)) ∧
    AnalyticOnNhd ℝ (mixedIntegerSeriesTransfer C (D.fieldRoom outer) D.normalization (D.source outer)
      T.cutData.cut (O.seriesOperations outer))
      (mixedIntegerSeriesDomain C (D.fieldRoom outer) D.normalization (D.source outer)
        T.cutData.cut (O.seriesOperations outer))) ∧
  (∀ n outer,
    let m := T.subsequence (O.subsequence n)
    let R := D.fieldRoom outer
    let Q := D.source outer
    let A := T.cutData.cut
    let y := D.endpointPoint m outer
    y ∈ mixedIntegerSeriesDomain C R D.normalization Q A (O.seriesOperations outer) ∧
    mixedIntegerSeriesLeft C D.normalization A y = D.secondaryPieceArguments A m outer true ∧
    mixedIntegerSeriesArguments C R D.normalization A (O.seriesOperations outer true) y =
      D.secondaryArguments A m outer ∧
    mixedIntegerSeriesRight C R D.normalization Q A (O.seriesOperations outer true) y =
      D.secondaryPieceArguments A m outer false ∧
    mixedIntegerSeriesTransfer C R D.normalization Q A (O.seriesOperations outer) y =
      K.solution (D.originalPoint m) (mixedEndpointTime
        (mixedReciprocalCut U.cut (C.layout (D.originalPoint m)).1 (C.layout (D.originalPoint m)).2.1) outer 1)) ∧
  ∀ outer x, x ∈ K.domain →
    mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1 < 1/2 →
    let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
    let y := mixedEndpointArguments C δ outer x (K.solution x (mixedEndpointTime δ outer 0))
    y ∈ mixedIntegerSeriesDomain C (D.fieldRoom outer) D.normalization (D.source outer)
      T.cutData.cut (O.seriesOperations outer) →
    mixedIntegerSeriesTransfer C (D.fieldRoom outer) D.normalization (D.source outer)
      T.cutData.cut (O.seriesOperations outer) y = K.solution x (mixedEndpointTime δ outer 1)

/-- The actual four ordinary operations construct both independent
open endpoint compositions. Their same source calls and literal actual
arguments are retained, as is the identity for every old argument.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_zero_slope_endpoint_series {D : MixedZeroSlopeEndpointData U}
    {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)
    (hdamp : S.damped = false) : O.EndpointSeries := by
  refine ⟨fun outer => ⟨mixedIntegerSeriesDomain_open C (D.fieldRoom outer) D.normalization
      (D.source outer) T.cutData.cut (O.seriesOperations outer),
    mixedIntegerSeriesTransfer_analytic C (D.fieldRoom outer) D.normalization
      (D.source outer) T.cutData.cut (O.seriesOperations outer)⟩,
    O.series_actual hdamp,?_⟩
  intro outer x hx hcut
  dsimp only
  intro hnew
  exact O.series_original hdamp outer x hx hcut hnew

end Hilbert16.RawPackets
