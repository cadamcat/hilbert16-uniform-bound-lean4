import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointBroadPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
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
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

abbrev MixedBoundaryLargeSecondaryOperationData.seriesOperations {T : MixedBoundaryLargeEndpointData F}
    {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B)
    (outer : Bool) : Bool → BoundedAnalyticOperation (1 + (1 + (D.spec.left.count + (D.spec.right.count + (1 + D.spec.ordinaryDimension))))) :=
  fun inner => (O.operation (outer,inner)).operation

/-- Both actual endpoints lie in their independent open sequential
composition domains. Literal ordinary and source argument identities
use the same four operations and the same two source libraries.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedBoundaryLargeSecondaryOperationData.series_actual {T : MixedBoundaryLargeEndpointData F}
    {B : MixedBoundaryLargeSecondaryCallData T} (O : MixedBoundaryLargeSecondaryOperationData B)
    (n : ℕ) (outer : Bool) :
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
      K.solution (T.originalPoint m) (mixedEndpointTime
        (F.shift (T.originalPoint m)) outer 1) := by
  let m := B.subsequence (O.subsequence n)
  let x := T.originalPoint m
  let δ := F.shift x
  let y := T.endpointPoint m outer
  let z := fun t => K.solution x (mixedEndpointTime δ outer t)
  let op := fun inner => O.operation (outer,inner)
  have hx : x ∈ K.domain := T.selection.admitted m
  have hδ₁ : δ ≤ 1 := (T.middle_admitted m).1.2.le.trans (by norm_num)
  obtain ⟨hL,hW,he,hh,hη,hi,hd,hs⟩ := F.endpoint_broad_path outer hx hδ₁
  have hc : y ∈ mixedIntegerSeriesCutDomain D.referenceCertificate T.normalization B.cutData.cut :=
    ⟨T.endpointClock_positive m outer,(B.tail (O.subsequence n) outer).1⟩
  have ha : mixedIntegerStateArguments D.referenceCertificate (T.fieldRoom outer) T.normalization B.cutData.cut y
      (z (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout y).1)) =
        T.secondaryArguments B.cutData.cut m outer := T.stateArguments_actual B.cutData.cut m outer
  have hnew : mixedIntegerStateArguments D.referenceCertificate (T.fieldRoom outer) T.normalization B.cutData.cut y
      (z (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout y).1)) ∈ (T.source outer).room.kernel.domain := by
    rw [ha]
    exact (B.tail (O.subsequence n) outer).2.2
  have hb (inner : Bool) : mixedEndpointArguments D.referenceCertificate (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout y).1)
      inner y (z (mixedEndpointTime (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout y).1) inner 0)) ∈
        ball (op inner).operation.center (op inner).operation.radius := O.admitted n (outer,inner)
  have hdomain := mixed_integer_series_domain_admitted D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    T.zero_rates rfl B.cutData.cut B.cutData.positive.le op y hW he hh hη z hi hd hs hc hnew hb
  have hlinks := mixed_integer_series_source_path D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    T.zero_rates rfl B.cutData.cut B.cutData.positive.le op y hdomain.1 hW he hh hη z hi hd hs
  have hvalue := mixed_integer_series_path_identity D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    T.zero_rates rfl B.cutData.cut B.cutData.positive.le op y hW he hh hη z hi hd hs hdomain
  refine ⟨hdomain,?_,hlinks.1.trans ha,hlinks.2.2,hvalue⟩
  change mixedEndpointArguments D.referenceCertificate _ true y (D.referenceCertificate.layout y).2.2.2.2.1 = _
  rw [T.endpointPoint_initial]
  change mixedEndpointArguments D.referenceCertificate _ true y (z 0) = mixedEndpointArguments D.referenceCertificate _ true y
    (z (mixedEndpointTime _ true 0))
  rw [(mixedEndpointTime_endpoints _).1]
  rfl

end Hilbert16.RawPackets
