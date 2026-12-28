import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointBroadPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesArguments
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual endpoint arguments belong to the same open three-stage domains -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

abbrev MixedZeroSlopeSecondaryOperationData.seriesOperations {D : MixedZeroSlopeEndpointData U}
    {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)
    (outer : Bool) : Bool → BoundedAnalyticOperation a :=
  fun inner => (O.operation (outer,inner)).operation

/-- Both actual endpoints lie in their independent open sequential
composition domains. Literal ordinary and source argument identities
use the same four operations and the same two source libraries.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedZeroSlopeSecondaryOperationData.series_actual {D : MixedZeroSlopeEndpointData U}
    {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)
    (hdamp : S.damped = false) (n : ℕ) (outer : Bool) :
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
        (mixedReciprocalCut U.cut (C.layout (D.originalPoint m)).1 (C.layout (D.originalPoint m)).2.1) outer 1) := by
  let m := T.subsequence (O.subsequence n)
  let x := D.originalPoint m
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  let y := D.endpointPoint m outer
  let z := fun t => K.solution x (mixedEndpointTime δ outer t)
  let F := fun inner => O.operation (outer,inner)
  have hx : x ∈ K.domain := D.selection.admitted m
  have hp := (C.admitted x).mp hx
  have hδ : 0 < δ := add_pos (div_pos U.cut_positive hp.1) (div_pos U.cut_positive hp.2.1)
  have hδ₁ : δ ≤ 1 := (D.middle_admitted m).1.le.trans (by norm_num)
  obtain ⟨hL,hW,he,hh,hη,hi,hd,hs⟩ := mixed_endpoint_broad_path C δ outer x hx hδ hδ₁
  have hc : y ∈ mixedIntegerSeriesCutDomain C D.normalization T.cutData.cut :=
    ⟨D.endpointClock_positive m outer,(T.tail (O.subsequence n) outer).1⟩
  have ha : mixedIntegerStateArguments C (D.fieldRoom outer) D.normalization T.cutData.cut y
      (z (T.cutData.cut/D.normalization.clock (C.layout y).1)) =
        D.secondaryArguments T.cutData.cut m outer := D.stateArguments_actual T.cutData.cut m outer
  have hnew : mixedIntegerStateArguments C (D.fieldRoom outer) D.normalization T.cutData.cut y
      (z (T.cutData.cut/D.normalization.clock (C.layout y).1)) ∈ (D.source outer).room.kernel.domain := by
    rw [ha]
    exact (T.tail (O.subsequence n) outer).2.2
  have hb (inner : Bool) : mixedEndpointArguments C (T.cutData.cut/D.normalization.clock (C.layout y).1)
      inner y (z (mixedEndpointTime (T.cutData.cut/D.normalization.clock (C.layout y).1) inner 0)) ∈
        ball (F inner).operation.center (F inner).operation.radius := O.admitted n (outer,inner)
  have hdomain := mixed_integer_series_domain_admitted C (D.fieldRoom outer) D.normalization (D.source outer)
    D.zero_rates hdamp T.cutData.cut T.cutData.positive.le F y hW he hh hη z hi hd hs hc hnew hb
  have hlinks := mixed_integer_series_source_path C (D.fieldRoom outer) D.normalization (D.source outer)
    D.zero_rates hdamp T.cutData.cut T.cutData.positive.le F y hdomain.1 hW he hh hη z hi hd hs
  have hvalue := mixed_integer_series_path_identity C (D.fieldRoom outer) D.normalization (D.source outer)
    D.zero_rates hdamp T.cutData.cut T.cutData.positive.le F y hW he hh hη z hi hd hs hdomain
  refine ⟨hdomain,?_,hlinks.1.trans ha,hlinks.2.2,hvalue⟩
  change mixedEndpointArguments C _ true y (C.layout y).2.2.2.2.1 = _
  rw [D.endpointPoint_initial]
  change mixedEndpointArguments C _ true y (z 0) = mixedEndpointArguments C _ true y
    (z (mixedEndpointTime _ true 0))
  rw [(mixedEndpointTime_endpoints _).1]
  rfl

end Hilbert16.RawPackets
