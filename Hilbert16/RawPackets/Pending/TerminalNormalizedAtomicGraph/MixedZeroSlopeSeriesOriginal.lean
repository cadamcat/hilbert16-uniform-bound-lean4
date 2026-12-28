import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointBroadPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesArguments
/-! # Both independent endpoint compositions agree on original old arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- For every old independent argument, either full endpoint path is
rewritten by its same three-stage source composition whenever its new
successive guards hold. The endpoint's own old admission is not assumed.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedZeroSlopeSecondaryOperationData.series_original {D : MixedZeroSlopeEndpointData U}
    {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)
    (hdamp : S.damped = false) (outer : Bool) (x : Space a) (hx : x ∈ K.domain)
    (hcut : mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1 < 1/2)
    (hnew : mixedEndpointArguments C
      (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) outer x
      (K.solution x (mixedEndpointTime (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) outer 0)) ∈
      mixedIntegerSeriesDomain C (D.fieldRoom outer) D.normalization (D.source outer)
        T.cutData.cut (O.seriesOperations outer)) :
    mixedIntegerSeriesTransfer C (D.fieldRoom outer) D.normalization (D.source outer)
      T.cutData.cut (O.seriesOperations outer)
      (mixedEndpointArguments C (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) outer x
        (K.solution x (mixedEndpointTime (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) outer 0))) =
      K.solution x (mixedEndpointTime (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) outer 1) := by
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  let y := mixedEndpointArguments C δ outer x (K.solution x (mixedEndpointTime δ outer 0))
  let z := fun t => K.solution x (mixedEndpointTime δ outer t)
  have hp := (C.admitted x).mp hx
  have hδ : 0 < δ := add_pos (div_pos U.cut_positive hp.1) (div_pos U.cut_positive hp.2.1)
  obtain ⟨hL,hW,he,hh,hη,hi,hd,hs⟩ := mixed_endpoint_broad_path C δ outer x hx hδ
    (hcut.le.trans (by norm_num))
  exact mixed_integer_series_path_identity C (D.fieldRoom outer) D.normalization (D.source outer)
    D.zero_rates hdamp T.cutData.cut T.cutData.positive.le
    (fun inner => O.operation (outer,inner)) y hW he hh hη z hi hd hs hnew

end Hilbert16.RawPackets
