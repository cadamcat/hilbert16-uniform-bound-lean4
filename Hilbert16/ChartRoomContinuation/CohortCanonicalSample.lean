import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartSampleAtoms
import Hilbert16.ChartRoomContinuation.CohortPayloadEvaluation
import Hilbert16.ChartRoomContinuation.CohortRetainedMarks
import Hilbert16.ChartRoomContinuation.CohortRoomRawEvaluation
import Hilbert16.ChartRoomContinuation.CohortWorkingRooms
import Hilbert16.ChartRoomContinuation.InterpolatedMemberChartRange
import Hilbert16.ChartRoomContinuation.SampleRawGerms
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FrameEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.FrameBackgroundEvaluation
/-! # Cohort samples with local copies at the selected chart marks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

open private atomicContext_rawRetag from Hilbert16.ChartRoomContinuation.CohortRetainedMarks

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
  (P : AtomicFrameCohort X)
  (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
  (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
    PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
  (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom X.packet.core)
  (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple X.packet.core s) (index : Fin s → ι)
  (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
  (fit : FramePolyPayloadLaterFit prepare A p Z
    (fun e => L.growthBound (index e)) L.contextGrowthBound)

local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point
local notation "D" => X.packet.data
local notation "src" => (fun R => frameContextSourceRequest X.packet.core
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit

/-- On the selected bands the chart's own logarithm marks supply the
context and polynomial evaluations. The result uses those marks
throughout the bands, including the neighborhoods of the sample input.
Source: `04-calculus.tex:90–158,223–241,245–313,795–817`. -/
theorem atomicFramePayload_evaluation_of_selectedChartRooms
    (restrictions : PlannedResponseStartRestrictions D)
    {Q R : Req} {κ : Type}
    {B : ControlledPacketTests H.signature H.point ((Datum).plan Q).working κ}
    {B' : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ}
    {points : κ → ℂ} {K : ComplexPathLiftControl}
    (out : SelectedRooms («D» := Datum) X.extension B B' points K)
    (logs : ∀ i sign j z, z ∈ ((B'.test i).geometry.room sign j).domain →
      ChartLogRegion (B'.test i).path j z) :
    ∃ evaluation : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B'.test i),
      (Admission).accepts R κ B' evaluation ∧
        ∀ i sign j, (evaluation i).lift sign j = flagBandLift (B'.test i).path j := by
  let J := framePolyPayloadContextRequest A p Z prepare src R
  let family := frameTestsRetype (S := (framePolyPayloadControlPlan A p Z R).working)
    (Q := ((D).plan J).working) B'
  have chart (i : κ) : ChartTestRooms X.extension (family.test i) := out.rooms.1 i
  have inside (i : κ) (sign : Bool) (j : Fin H.scaleCount) :
      ((family.test i).geometry.room sign j).domain ⊆
        chartFramePreimage (family.test i) X.extension.domain := by
    obtain ⟨I⟩ := out.interpolated i
    exact I.room_subset_chartFramePreimage sign j
  obtain ⟨threshold, numeric, coverage⟩ := X.packet.family_coverage J family chart
  have selected (i : κ) : ∃ evaluation : PacketEvaluation X.packet.core (family.test i),
      ChartFrameBackgroundEvaluation X.extension X.packet.regular evaluation ∧
        ∀ sign j, evaluation.lift sign j = flagBandLift (B'.test i).path j := by
    let flag := chartFramePacket_flagEvaluation X.packet (family.test i)
      (B'.free_rules i) (chart i) (fun sign j _ hz => (inside i sign j hz).2) (logs i)
    obtain ⟨cut, _, ready, _⟩ := PlannedFrom.coverage_cut (family.test i) threshold numeric
    have eventual : ∀ᶠ u in atTop, threshold.Ready (family.test i).path u :=
      (eventually_gt_atTop cut).mono (fun u hu => ready u hu)
    obtain ⟨raw⟩ := chartFrame_rawEvaluation_on_rooms_of_retag (atomicContext_rawRetag P)
      X.packet.regular X.packet.backgroundAtlas_frame flag (fun _ => some (family.test i).path)
      threshold (coverage i) eventual (inside i)
    obtain ⟨evaluation, lift, background⟩ := frameBackgroundEvaluation_exists X.extension X.packet.regular
      X.packet.backgroundAtlas_frame (family.test i) (inside i) (flag.extend raw)
    exact ⟨evaluation, background, fun sign j => congrFun (congrFun lift sign) j⟩
  choose context background keep using selected
  obtain ⟨evaluation, admitted, lift⟩ := atomicFramePayload_evaluation_of_selectedContext
    P hstates prepare refines W L prepareWords A index hindex p Z fit restrictions R B'
    context out.rooms.1 background
  exact ⟨evaluation, admitted, fun i sign j => (congrFun (congrFun (lift i) sign) j).trans (keep i sign j)⟩

/-- A local copy of each requested raw germ at the selected mark suffices
for sample incidence and chart admission. Source: `04-calculus.tex:90–122,223–241,663–694`. -/
theorem atomicFramePayload_sampleAtoms_of_selected_germs
    {Q R : Req} {κ : Type}
    {B : ControlledPacketTests H.signature H.point ((Datum).plan Q).working κ}
    {B' : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ}
    (old : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B.test i))
    (base : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B'.test i))
    (admitted : (Admission).accepts R κ B' base)
    {atoms : List (PacketAtom (framePolyPayloadCore A p Z))} {points : κ → ℂ}
    {K : ComplexPathLiftControl} (out : SelectedRooms («D» := Datum) X.extension B B' points K)
    (germs : ∀ i, RawSampleGerms (old i) (base i) atoms (points i))
    (someRoom : ∀ i, ∃ sign j, points i ∈ ((B.test i).geometry.room sign j).domain)
    (incident : ∀ i atom, atom ∈ atoms → points i ∈ atom.domain (old i)) :
    ∃ evaluation : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B'.test i),
      SampleAtoms («D» := Datum) old evaluation atoms points ∧ (Admission).accepts R κ B' evaluation := by
  classical
  have frame := (framePolyPayloadAtom A p Z).backgroundAtlas_frame.trans X.packet.backgroundAtlas_frame
  have logarithm := (framePolyPayloadAtom A p Z).logarithm_frame.trans X.packet.logarithm_frame
  have tested (i : κ) : points i ∈ (B'.test i).ordinary.domain ∩ (B'.test i).path.domain := by
    obtain ⟨sign, j, hz⟩ := someRoom i
    have kept := out.bands i sign j hz
    exact ⟨((B'.test i).room_ordinary_range kept).1, (B'.test i).geometry.path_domain sign j kept⟩
  have sample (i : κ) := chartSample_evaluation_of_rawGerms frame logarithm (old i) (base i) atoms
    (tested i) (out.input i).symm (congrFun (out.freeLog i) (points i)).symm (out.bands i) (germs i)
  choose ev lift result using sample
  obtain ⟨context, background, original, members⟩ := admitted
  exact ⟨ev, ⟨fun i a ha => (result i a ha (incident i a ha)).1,
    fun i a ha => (result i a ha (incident i a ha)).2⟩,
    ⟨context, background, fun i => (original i).trans (lift i).symm, members⟩⟩

#print axioms atomicFramePayload_evaluation_of_selectedChartRooms
#print axioms atomicFramePayload_sampleAtoms_of_selected_germs

end Hilbert16.FramePolynomial.ChartRoomAssembly
