import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeWholeFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Every original independent flow and jet agrees with the full composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

theorem fullFirstValue_original (series : O.EndpointSeries) {x : Space a}
    (hx : x ∈ O.fullEntryDomain) : O.fullFirstValue x = K.solution x (F.shift x) := by
  have hl := F.leftArguments_original hx.1.1
  have ha : F.leftArguments x ∈ O.endpointDomain true := hx.2
  rw [hl] at ha
  unfold fullFirstValue
  rw [hl]
  exact (series.2.2 true x hx.1.1 hx.1.2 ha).trans
    (congrArg (K.solution x) (mixedEndpointTime_endpoints _).2.1)

theorem fullMiddleArguments_original (series : O.EndpointSeries) {x : Space a}
    (hx : x ∈ O.fullEntryDomain) : O.fullMiddleArguments x = F.arguments x := by
  unfold fullMiddleArguments
  rw [O.fullFirstValue_original series hx]
  exact F.stateArguments_actual hx.1.1

theorem fullMiddleValue_original (series : O.EndpointSeries) (whole : F.WholeMiddle)
    {x : Space a} (hx : x ∈ O.fullSourceDomain) :
    O.fullMiddleValue x = K.solution x (1-F.shift x) := by
  have ha := O.fullMiddleArguments_original series hx.1
  have hn : F.arguments x ∈ F.source.room.kernel.domain := by
    rw [← ha]
    exact hx.2
  unfold fullMiddleValue
  rw [ha]
  exact (whole.2.2.2 x ⟨hx.1.1,hn⟩).2

theorem fullRightArguments_original (series : O.EndpointSeries) (whole : F.WholeMiddle)
    {x : Space a} (hx : x ∈ O.fullSourceDomain) :
    O.fullRightArguments x = F.actualEndpointArguments false x := by
  unfold fullRightArguments MixedBoundaryLargeSource.actualEndpointArguments
  rw [O.fullMiddleValue_original series whole hx,(mixedEndpointTime_endpoints _).2.2.1]

/-- The two independent endpoint identities and the same central source
compose on one OPEN old domain. Every intermediate argument is identified
before a graph restriction. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem fullDomain_original (series : O.EndpointSeries) (whole : F.WholeMiddle)
    {x : Space a} (hx : x ∈ O.fullDomain) :
    O.fullMiddleArguments x = F.arguments x ∧
    O.fullRightArguments x = F.actualEndpointArguments false x ∧
    O.fullTransfer x = K.transfer x := by
  have hr := O.fullRightArguments_original series whole hx.1
  have hb : O.fullRightArguments x ∈ O.endpointDomain false := hx.2
  rw [hr] at hb
  refine ⟨O.fullMiddleArguments_original series hx.1.1,hr,?_⟩
  unfold fullTransfer
  rw [hr]
  exact (series.2.2 false x hx.1.1.1.1 hx.1.1.1.2 hb).trans
    ((congrArg (K.solution x) (mixedEndpointTime_endpoints _).2.2.2).trans
      (K.transfer_identity x hx.1.1.1.1).symm)

/-- The actual original source and endpoint admissions imply every
successive independent guard of the same seven-stage composition.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem fullDomain_admitted (series : O.EndpointSeries) (whole : F.WholeMiddle)
    {x : Space a} (hx : x ∈ F.cutDomain)
    (hn : F.arguments x ∈ F.source.room.kernel.domain)
    (hb : ∀ outer, F.actualEndpointArguments outer x ∈ O.endpointDomain outer) :
    x ∈ O.fullDomain := by
  have hl : x ∈ O.fullEntryDomain := by
    refine ⟨hx,?_⟩
    change F.leftArguments x ∈ O.endpointDomain true
    rw [F.leftArguments_original hx.1]
    exact hb true
  have hs : x ∈ O.fullSourceDomain := by
    refine ⟨hl,?_⟩
    change O.fullMiddleArguments x ∈ F.source.room.kernel.domain
    rw [O.fullMiddleArguments_original series hl]
    exact hn
  refine ⟨hs,?_⟩
  change O.fullRightArguments x ∈ O.endpointDomain false
  rw [O.fullRightArguments_original series whole hs]
  exact hb false

/-- Equality on the open old independent domain identifies every old
independent derivative, of arbitrary order, before graph ties.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
theorem full_old_jets (series : O.EndpointSeries) (whole : F.WholeMiddle)
    (word : List (Fin a)) {x : Space a} (hx : x ∈ O.fullDomain) :
    independentJet word O.fullTransfer x = independentJet word K.transfer x := by
  apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
  filter_upwards [O.fullDomain_open.mem_nhds hx] with y hy
  exact (O.fullDomain_original series whole hy).2.2

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
