import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.AtomicPayloadResponse
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.PayloadAnchorLaws
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadFromSeededFamily
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.ChartRoomContinuation
import Hilbert16.FramePolynomial.Pending.ContextNext
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FrameOverlayLaterStep
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.PayloadControlPlanFit
import Hilbert16.FramePolynomial.PreparedCohortRecipes
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FrameEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.AtomicFrameSeedContinuation
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.Pending.ContinuableClosed
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
/-! # Complex datum laws of the atomic framed polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

variable (P : AtomicFrameCohort X)

variable (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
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
local notation "Src" => atomicFramePayloadSource P

local notation "src" => (fun R => frameContextSourceRequest X.packet.core
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "base" => framePolyContextRequest D A p prepare src
local notation "Payload" => framePolyCutPayloadData D hstates Src prepare refines W L prepareWords A index hindex p Z fit
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Core" => framePolyPayloadCore A p Z

/-- The actual atomic polynomial has the context's controlled response
and complete lifts on its admitted evaluation families. Each lift
keeps the input angles at the retained joins of the prepared request.
Source: `03-separation.tex:91–112,142–147,1211–1287`,
`04-calculus.tex:46–77,223–241,245–313,663–673,745–786`. -/
def atomicFramePolyPayload_pathSupply
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions D)
    (recipes : ChartRoomAssembly.PreparedCohortRecipes P L index) :
    { supply : RoomComplexPathSupply Core Datum //
      supply.rooms = chartSupplyRooms Datum X.extension
        (atomicFramePolyPayload_rooms P hstates prepare refines W L prepareWords A index hindex p Z fit) ∧
      ChartRoomLifts Datum X.extension supply.evaluations supply.ready } := by
  let Ready := FramePolyPayloadReady D hstates Src prepare refines W L prepareWords A index hindex p Z fit
  have controls {R Q : Req} (ready : Ready R Q) := complexSupplyReady_spec Datum R Q ready.1.1
  have paths := chartRoom_continuation.2.2 P hstates prepare refines W L prepareWords A index hindex p Z fit
    sources restrictions recipes
  refine ⟨{
    rooms := chartSupplyRooms Datum X.extension
      (atomicFramePolyPayload_rooms P hstates prepare refines W L prepareWords A index hindex p Z fit)
    evaluations := Admission
    ready := Ready
    ready_exists := framePolyPayloadReady_exists D hstates Src prepare refines W L prepareWords
      A index hindex p Z fit
    ready_enlarge := fun _ _ _ paid more joins buffers safe collar =>
      framePolyPayloadReady_enlarge D hstates Src prepare refines W L prepareWords A index hindex p Z fit
        paid more joins buffers safe collar
    refines := fun _ _ ready => (controls ready).1
    retained_joins := fun _ _ ready => (controls ready).2.1
    buffer_requests := fun _ _ ready => (controls ready).2.2.1
    safe_interval := fun _ _ ready => (controls ready).2.2.2.1
    collar_window := fun _ _ ready => (controls ready).2.2.2.2.1
    order := fun _ _ ready => (controls ready).2.2.2.2.2
    planned := fun _ _ ready => ready.1.2.1
    controlled_response := ?_
    lifts := ?_ }, rfl, paths⟩
  · intro R Q _ κ A seed covers rooms taylor
    obtain ⟨response, admitted, chart, taylor', ordinary, anchor, cuts, growth, keeps⟩ :=
      atomicFramePolyPayload_controlledResponse_receipt P hstates prepare refines W L prepareWords
        _ index hindex p Z fit restrictions Q A seed covers rooms.1 taylor
    exact ⟨response, admitted, FixedChartRooms.response rooms response keeps chart, taylor', ordinary,
      anchor, cuts, growth, keeps⟩
  · intro R Q ready ι T ev accepted covered fixed control atoms order μ
    obtain ⟨K, H, paid, make⟩ :=
      paths R Q ready ι T ev accepted covered fixed control atoms order μ
    refine ⟨K, H, paid, ?_⟩
    intro points anchor small far domain samples occurrences nonreal angular inside
    obtain ⟨lifted, request, selected, _, rest⟩ :=
      make points anchor small far domain samples occurrences nonreal angular inside
    exact ⟨lifted, request, selected, rest⟩

include hstates prepare refines W L prepareWords index hindex fit in
/-- The original prepared datum supplies all four complex test laws of the
atomic framed polynomial. The bounds and rebase refer to its native anchors.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,223–241,245–313. -/
theorem atomicFramePolyPayload_complexDatumLaw
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions D)
    (starts : CertifiedFamilyStartRestrictions (D).uniform_forward_anchors)
    (rebases : CertifiedFamilyRebaseDomains (D).uniform_forward_anchors)
    (recipes : ChartRoomAssembly.PreparedCohortRecipes P L index) :
    ComplexDatumLaw Core := by
  refine ⟨Datum, ⟨(atomicFramePolyPayload_pathSupply P hstates prepare refines W L prepareWords
    A index hindex p Z fit sources restrictions recipes).val⟩, ?_, ?_, ?_⟩
  · change CertifiedFamilyStartRestrictions (Payload).uniform_forward_anchors
    exact framePolyCutPayload_startRestrictions D hstates Src prepare refines W L prepareWords
      A index hindex p Z fit starts
  · change CertifiedFamilyRebaseDomains (Payload).uniform_forward_anchors
    exact framePolyCutPayload_rebaseDomains_onData D hstates Src prepare refines W L prepareWords
      A index hindex p Z fit rebases
  · change AvailabilityLabelGrowth (Payload).availability (Payload).uniform_forward_anchors.growthBound
    exact framePolyCutPayload_labelGrowth D hstates Src prepare refines W L prepareWords A index hindex p Z fit

#print axioms atomicFramePolyPayload_complexDatumLaw

end Hilbert16.FramePolynomial
