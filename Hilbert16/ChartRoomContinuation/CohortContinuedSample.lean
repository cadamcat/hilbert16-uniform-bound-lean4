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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartContinuedFlagEvaluation
import Hilbert16.ChartRoomContinuation.CohortCanonicalSample
import Hilbert16.ChartRoomContinuation.CohortPayloadEvaluation
import Hilbert16.ChartRoomContinuation.CohortRetainedMarks
import Hilbert16.ChartRoomContinuation.CohortRoomRawEvaluation
import Hilbert16.ChartRoomContinuation.InterpolatedContinuedMarks
import Hilbert16.ChartRoomContinuation.InterpolatedMemberChartRange
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.FrameBackgroundEvaluation
/-! # Cohort evaluations with one continued mark per test -/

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

/-- The selected context and polynomial can use a common continued mark
for every band of each test. That mark covers the independent sample
whenever the sample is in one of the preserved angular rooms.
Source: `04-calculus.tex:90–158,223–241,245–313,795–817`. -/
theorem atomicFramePayload_evaluation_of_continuedChartRooms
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
        (∀ i sign j, (evaluation i).lift sign j = some (B'.test i).path) ∧
        ∀ i, (∃ sign j, points i ∈ ((B.test i).geometry.room sign j).domain) →
          (B.test i).input (points i) ∈ flagLogDomain X.extension (some (B'.test i).path) := by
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
        ∀ sign j, evaluation.lift sign j = some (B'.test i).path := by
    obtain ⟨I⟩ := out.interpolated i
    have interpolated : InterpolatedMember X.extension (family.test i) :=
      ⟨I.request, I.scheme, I.sample, I.bump, I.bump_positive, I.bump_le, I.formula,
        I.strip_width, I.entire, I.value, I.reference, I.range, I.compact, I.chart, I.maps,
        I.determination⟩
    obtain ⟨flag, flagMark⟩ := chartFrame_flagEvaluation_of_continuedMark X.packet
      (family.test i) interpolated (B'.free_rules i) (chart i) (logs i)
    obtain ⟨cut, _, ready, _⟩ := PlannedFrom.coverage_cut (family.test i) threshold numeric
    have eventual : ∀ᶠ u in atTop, threshold.Ready (family.test i).path u :=
      (eventually_gt_atTop cut).mono (fun u hu => ready u hu)
    obtain ⟨raw⟩ := chartFrame_rawEvaluation_on_rooms_of_retag (atomicContext_rawRetag P)
      X.packet.regular X.packet.backgroundAtlas_frame flag (fun _ => some (family.test i).path)
      threshold (coverage i) eventual (inside i)
    obtain ⟨evaluation, lift, background⟩ := frameBackgroundEvaluation_exists X.extension X.packet.regular
      X.packet.backgroundAtlas_frame (family.test i) (inside i) (flag.extend raw)
    exact ⟨evaluation, background, fun sign j =>
      (congrFun (congrFun lift sign) j).trans (flagMark sign j)⟩
  choose context background keep using selected
  obtain ⟨evaluation, admitted, lift⟩ := atomicFramePayload_evaluation_of_selectedContext
    P hstates prepare refines W L prepareWords A index hindex p Z fit restrictions R B'
    context out.rooms.1 background
  refine ⟨evaluation, admitted, fun i sign j =>
    (congrFun (congrFun (lift i) sign) j).trans (keep i sign j), ?_⟩
  intro i someRoom
  obtain ⟨sign, j, hz⟩ := someRoom
  obtain ⟨I⟩ := out.interpolated i
  have kept := out.bands i sign j hz
  have domain := (I.continuedMark_on_room (B'.free_rules i) kept (logs i sign j (points i) kept)).1
  exact out.input i ▸ domain

#print axioms atomicFramePayload_evaluation_of_continuedChartRooms

end Hilbert16.FramePolynomial.ChartRoomAssembly
