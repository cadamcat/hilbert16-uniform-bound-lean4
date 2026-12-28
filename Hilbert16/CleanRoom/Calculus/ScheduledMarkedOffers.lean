import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.CleanRoom.Calculus.ScheduledFittedReply
import Hilbert16.CleanRoom.Calculus.ScheduledNativeOffers
import Hilbert16.CleanRoom.Calculus.ScheduledSampleLift
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleInput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Marked lifts of scheduled native and stored replies

The member can use an evaluation already stored at its marks. New
sample offers are lifted at the common demand of the scheduled plan.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth} (S : ScheduledNativePlan ctx P near)
  (step : ScheduledNativeState.Continues ctx P) (regime : PacketRegimeWitness Out) (prepare : S.Rebases step)
  {order : ℕ} (coherence : PacketCoherence Out order S.fitted) (V : RoomComplexPathSupply C ctx)

local notation "datumOut" => S.datum step regime prepare order coherence

/-- Accept a native evaluation or an evaluation already stored at its marks. -/
def reservedMarkedOffers (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) :
    DatumEvaluationRooms Out (datumOut) where
  accepts Q ι A E := (S.reservedOffers step regime prepare coherence V).accepts Q ι A E ∨
    MarkedHistories (data := datumOut) mark Q A E

variable (samples : PacketAvailability.ContinuesStates (ScheduledSampleState.Recorded ctx P))

include samples in
/-- Both an actual native offer and an existing marked history lift at the selected ready request.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:36–77,223–241,663–817`. -/
theorem reservedMarkedSamples {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (level : order = ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (ctx.plan R).working ι), ctx.familyRooms R ι A →
      A.InAngularRooms ∧ ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l)) :
    MarkedSamples mark (S.reservedSampleRooms step regime prepare coherence)
      (S.reservedMarkedOffers step regime prepare coherence V mark)
      (PreparedComplexReady (datumOut) V S.native) := by
  intro R Q ready ι A E accepted _ room _ atoms jets μ
  let rooms := S.reservedSampleRooms step regime prepare coherence
  let offers := S.reservedMarkedOffers step regime prepare coherence V mark
  have again {κ : Type} (B : ControlledPacketTests F b (S.fitted R).working κ)
      (G : ∀ i, PacketEvaluation Out (B.test i))
      (held : MarkedHistories (data := datumOut) mark R B G) :
      offers.accepts R κ B G := Or.inr held
  rcases accepted with ⟨q, pays, same, enough, ⟨offer⟩⟩ | existing
  · have nativeQ := V.ready_enlarge (S.native R) Q q ready.2.2.2.2
      pays.refines same pays.buffers pays.safe pays.collar
    have admitted : FamilyAdmittedAt carrier A (S.reserve Q) := rooms.family_of Q ι A room
    have carried : ctx.carrier.Carries A := S.projects admitted.2.1
    exact S.liftOfOffer step regime prepare level coherence samples marked atMarks contextRooms main backgrounds
      rooms offers nativeQ enough A admitted.1 carried E offer atoms jets μ again
  · let data := datumOut
    obtain ⟨_, joins, earlier, _, _⟩ := ready
    let cut := (S.fitted R).working.refines_familyAdmission (S.reserve_nonnegative R)
    have paid : PaysFiniteRequest (S.fitted R).working (S.fitted Q).working :=
      (show PaysFiniteRequest (S.fitted R).working
        ((S.fitted R).working.familyAdmission (S.reserve R) (S.reserve_nonnegative R)) from
        ⟨cut, fun _ h => h, le_rfl, le_rfl⟩).trans
        (earlier.trans (plannedRequest_pays (S.fitted Q)))
    have readEarlier := earlier.refines.trans (S.fitted Q).refines
    have kept : (S.fitted Q).working.retainedJoins = (S.fitted R).working.retainedJoins :=
      (S.plan_joins ctx Q).trans (joins.trans (S.plan_joins ctx R).symm)
    have admission : data.Admits R (fullRoomWeakenFamily A paid.refines A.commonBound le_rfl) := by
      let B := fullRoomWeakenFamily A readEarlier A.commonBound le_rfl
      have angular := existing.2.1
      have carried := existing.2.2.1
      refine ⟨ControlledPacketTests.InAngularRooms.of_refines paid.refines (fun _ => rfl) angular,
        CarriedFamily.weaken carried paid.refines (fun _ => rfl), S.reserve_nonnegative R, ?_⟩
      exact ⟨⟨B, ⟨ControlledPacketTests.InAngularRooms.of_refines readEarlier (fun _ => rfl) angular,
        CarriedFamily.weaken carried readEarlier (fun _ => rfl)⟩,
        fun i => (PacketTest.weaken_trans (A.test i) cut readEarlier).symm⟩⟩
    obtain ⟨K, lift⟩ := existing.marked_lifts_of_admission (S.reservedSampleRooms step regime prepare coherence) offers
      again paid admission kept (fun _ h => (List.not_mem_nil h).elim) jets atoms
    exact ⟨K, A.threshold, fun e used => ⟨e, used, rfl⟩,
      fun points sample => lift points sample.anchor sample.ready sample.inside⟩

#print axioms reservedMarkedSamples

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
