import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
import Hilbert16.FramePolynomial.Pending.ChartRoomContinuation
import Hilbert16.FramePolynomial.AtomicPayloadResponse
/-! # Complex datum laws of the atomic framed polynomial -/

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

end Hilbert16.FramePolynomial
