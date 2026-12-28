import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedOffers
import Hilbert16.CleanRoom.Calculus.ScheduledNativeOffers
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawAskedGrowth
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The marked forward continuation of a scheduled member

The room, the input preparation and the path lift use the same
native offer. The selected reply gives the forward estimates at
every paid subrequest with its original growth rate.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth} (S : ScheduledNativePlan ctx P near)
  (step : ScheduledNativeState.Continues ctx P) (regime : PacketRegimeWitness Out) (prepare : S.Rebases step)
  {order : ℕ} (coherence : PacketCoherence Out order S.fitted) (V : RoomComplexPathSupply C ctx)

local notation "datumOut" => S.datum step regime prepare order coherence

set_option maxHeartbeats 4200000 in
theorem markedForward {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (samples : PacketAvailability.ContinuesStates (ScheduledSampleState.Recorded ctx P))
    (level : order = ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks ctx.carrier mark Out)
    (retained : RetainedContinuation ctx mark)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (forward : FullForwardData ctx)
    (fits : ∀ Q, (ctx.plan Q).working.Refines ((S.fitted Q).working.withItems (ctx.plan Q).working))
    (covered : ∀ Q, ctx.familyReserve Q ≤ S.reserve Q) :
    ∃ T : RoomComplexPathSupply Out datumOut, MarkedSamples mark T.rooms T.evaluations T.ready ∧
      ForwardContinuation datumOut T ∧ T.ready = PreparedComplexReady datumOut V S.native := by
  let rooms := S.reservedSampleRooms step regime prepare coherence
  have lift := S.reservedMarkedSamples step regime prepare coherence V samples level marked atMarks
    retained.angular main backgrounds
  have responses := S.nativeResponses step regime prepare coherence (V := V) forward fits covered
  let T : RoomComplexPathSupply Out datumOut := {
    rooms := rooms
    evaluations := S.reservedMarkedOffers step regime prepare coherence V mark
    ready := PreparedComplexReady datumOut V S.native
    ready_exists := preparedComplexReady_exists _ V S.native (fun R => S.joins R)
    ready_enlarge := fun _ _ _ ready refines joins buffers safe collar =>
      preparedComplexReady_enlarge _ V S.native ready ⟨refines, buffers, safe, collar⟩ joins
    refines := fun _ _ ready => (preparedComplexReady_spec _ V S.native ready).1
    retained_joins := fun _ _ ready => (preparedComplexReady_spec _ V S.native ready).2.1
    buffer_requests := fun _ _ ready => (preparedComplexReady_spec _ V S.native ready).2.2.1
    safe_interval := fun _ _ ready => (preparedComplexReady_spec _ V S.native ready).2.2.2.1
    collar_window := fun _ _ ready => (preparedComplexReady_spec _ V S.native ready).2.2.2.2.1
    order := fun _ _ ready => (preparedComplexReady_spec _ V S.native ready).2.2.2.2.2.1
    planned := fun _ _ ready => (preparedComplexReady_spec _ V S.native ready).2.2.2.2.2.2.1
    controlled_response := by
      intro R Q ready ι A seed cover room taylor
      obtain ⟨O, offer, admitted, regular, ordinary, anchor, cuts, grows, joins⟩ :=
        responses R Q ready ι A seed cover (rooms.family_of Q ι A room) taylor
      exact ⟨O, Or.inl offer, rooms.selected_angular Q ι O.family admitted (fun i => (O.evaluation i).flag),
        regular, ordinary, anchor, cuts, fun L ext => grows L (ext.refines.trans (S.fitted Q).refines), joins⟩
    lifts := by
      intro R Q ready ι A E accepted covers room taylor atoms jets μ
      obtain ⟨K, H, names, use⟩ := lift R Q ready ι A E accepted covers room taylor atoms jets μ
      refine ⟨K, H, names, fun points anchor small far domain inside occurs nonreal incident ordinary => ?_⟩
      obtain ⟨L, request, newRoom, again, kept, _, _, zero, affine⟩ :=
        use points ⟨anchor, small, far, domain, inside, occurs, nonreal, incident, ordinary⟩
      exact ⟨L, request, newRoom, again, kept, zero, affine⟩ }
  refine ⟨T, lift, ?_, rfl⟩
  intro R Q ready ι A seed cover room taylor rates
  obtain ⟨O, offer, admitted, regular, ordinary, anchor, cuts, grows, joins⟩ :=
    responses R Q ready ι A seed cover (rooms.family_of Q ι A room) taylor
  have outputRates := O.rateGap rates
  obtain ⟨H, numerical, targets, losses⟩ := response_forward_of_rate_family O rates
  have continued := rooms.selected_angular Q ι O.family admitted (fun i => (O.evaluation i).flag)
  exact ⟨O, joins, Or.inl offer, continued, outputRates, regular, ordinary, anchor, cuts,
    fun L ext => (grows L (ext.refines.trans (S.fitted Q).refines)).rateGap outputRates,
    fun _ labels uses words transitions => (labelGrowth_of_asked S.shape grows labels uses words transitions).rateGap outputRates,
    ⟨H, numerical, targets⟩, losses⟩

#print axioms markedForward

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
