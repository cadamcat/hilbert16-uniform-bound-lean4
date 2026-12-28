import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ReplyKeepsJoins
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorReceipts
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledFittedReply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleAdmission
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleInput
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleReading
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The native offers of a scheduled member

The old datum first reads its admission with the extra reserve. Its
actual response supplies the marks on the selected scalar's literal
working reply, including the estimates of every paid subrequest.
Source: `03-separation.tex:91–112,142–147,191–205`;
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

def reservedSampleRooms : SupplyRooms Out (datumOut) :=
  SupplyRooms.ofAdmissions _ (fun _ _ _ admitted => admitted)

def reservedOffers : DatumEvaluationRooms Out (datumOut) where
  accepts Q _ A E := ∃ q, PaysFiniteRequest Q q ∧ q.retainedJoins = Q.retainedJoins ∧
    (ctx.plan q).working.taylorOrder ≤ (S.fitted Q).working.taylorOrder ∧
    Nonempty (NativeSampleAtAnchor V q A fun i => S.same.symm.flag (E i).flag)

variable {V}

theorem replyOnOffer {Q q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (S.fitted Q).working ι} {seed : ∀ i, PacketFlagEvaluation Out (A.test i)}
    (B : ControlledPacketTests F b (replyReferenceRequest (S.fitted Q).working (S.reserve Q) (S.reserve_nonnegative Q)) ι)
    (angular : B.InAngularRooms) (held : carrier.Carries B)
    (pays : PaysFiniteRequest Q q) (joins : q.retainedJoins = Q.retainedJoins)
    (enough : (ctx.plan q).working.taylorOrder ≤ (S.fitted Q).working.taylorOrder) :
    let read := B.weaken (refines_replyReference (S.fitted Q).working (S.reserve_nonnegative Q)) rfl
    ∀ {H : RateThreshold m} (flags : ∀ i, PacketFlagEvaluation Out (read.test i)),
    FlagSourceStartAdvance seed flags H →
    NativeSampleAtAnchor V q read (fun i => S.same.symm.flag (flags i)) →
    (∀ i, (A.test i).workingAnchor ≤ (read.test i).workingAnchor) →
    (∀ i, (read.test i).ordinary = (A.test i).ordinary) →
    ∃ O : FlagPacketResponse A seed,
      (S.reservedOffers step regime prepare coherence V).accepts Q ι O.family O.evaluation ∧
      FamilyAdmittedAt carrier O.family (S.reserve Q) ∧
      Nonempty (OrdinaryTaylorControl O.family (S.fitted Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (S.fitted Q) O ∧
      (∀ L, L.Refines (S.fitted Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧ O.KeepsJoins := by
  intro read H flags advance offer later ordinary
  let fit := refines_replyReference (S.fitted Q).working (S.reserve_nonnegative Q)
  have taylor := ordinaryTaylorControl_of_weaken (B := read) fit (fun _ => rfl) held.taylor
  have active : FamilyAdmittedAt carrier read (S.reserve Q) :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
      CarriedFamily.weaken held fit (fun _ => rfl),
      PreparedBefore.ofLiteral (S.reserve_nonnegative Q) B ⟨angular, held⟩ fit⟩
  obtain ⟨response, exactFamily, cuts, keeps, grows, _, _, _, _⟩ :=
    S.literalReplies Q ι B angular (S.projects held) flags
  let O := advance.response response
  have sameFamily : O.family = read := exactFamily
  have accepted : Nonempty (NativeSampleAtAnchor V q O.family (fun i => S.same.symm.flag (O.evaluation i).flag)) := by
    exact ⟨offer.onFamily sameFamily.symm (fun i => S.same.symm.flag (O.evaluation i).flag)
      (fun i sign j => response.lifts i sign j)⟩
  refine ⟨O, ⟨q, pays, joins, enough, accepted⟩, sameFamily.symm ▸ active, sameFamily.symm ▸ taylor,
    fun i => ?_, fun i => ?_, cuts, grows,
    advance.response_keepsJoins response keeps⟩
  · rw [sameFamily]
    exact ordinary i
  · rw [sameFamily]
    exact later i

theorem nativeResponses (forward : FullForwardData ctx)
    (contextFits : ∀ Q, (ctx.plan Q).working.Refines ((S.fitted Q).working.withItems (ctx.plan Q).working))
    (reserveCovered : ∀ Q, ctx.familyReserve Q ≤ S.reserve Q) :
    ∀ R Q, PreparedComplexReady (datumOut) V S.native R Q →
    ∀ (ι : Type) (A : ControlledPacketTests F b (S.fitted Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i)),
    A.Covers (S.fitted Q).comparisons → FamilyAdmittedAt carrier A (S.reserve Q) →
    OrdinaryTaylorControl A (S.fitted Q).working.taylorOrder →
    ∃ O : FlagPacketResponse A seed,
      (S.reservedOffers step regime prepare coherence V).accepts Q ι O.family O.evaluation ∧
      FamilyAdmittedAt carrier O.family (S.reserve Q) ∧
      Nonempty (OrdinaryTaylorControl O.family (S.fitted Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (S.fitted Q) O ∧
      (∀ L, L.Refines (S.fitted Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧ O.KeepsJoins := by
  intro R Q ready ι A seed _ admitted _
  let W := (S.fitted Q).working
  obtain ⟨K, rates, regular⟩ := rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let base := rateGapInput A K rates regular
  obtain ⟨nonnegative, ⟨reference⟩⟩ := admitted.2.2
  let B : ControlledPacketTests F b (replyReferenceRequest W (S.reserve Q) (S.reserve_nonnegative Q)) ι := reference.reference
  have paths (i : ι) : (B.test i).path = (base.test i).path := (congrArg PacketTest.path (reference.reads i)).symm
  let earlier := withReadingThreshold B base paths
  let fit := refines_replyReference W (S.reserve_nonnegative Q)
  let read := earlier.weaken fit rfl
  have sameTest : base.test = read.test := funext reference.reads
  let flags := Hilbert16.Blueprint.flagsOnReading sameTest seed
  have held : carrier.Carries earlier :=
    ⟨reference.admitted.2.tuned, reference.admitted.2.side_power, reference.admitted.2.references, reference.admitted.2.taylor⟩
  have earlierRates : CommonFar earlier earlier.threshold := rateGapInput_rates A rates regular
  have shorter : (ctx.plan Q).working.backstep ≤ W.backstep := (contextFits Q).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨X⟩ := admittedNativeReply_on_reserved_sample_cut V ready.2.2.2.2 shorter (contextFits Q)
    (S.reserve Q) (S.reserve_nonnegative Q) earlier reference.admitted.1 (S.projects held)
    forward (reserveCovered Q) earlierRates (fun i => S.same.symm.flag (flags i))
  obtain ⟨B', angular, carried, responseFlags, advance, ordinary, later, starts, names, sample⟩ :=
    X.earlierReadingAtSamples shorter reference.admitted.1 held flags
  have marks (i : ι) (sign : Bool) (j : Fin m) :
      (S.same.symm.flag (responseFlags i)).lift sign j = (S.same.symm.flag (flags i)).lift sign j := advance.lifts i sign j
  let offer := X.sampleAtAnchor_onEarlierReading shorter advance.toSourceFamilyStartAdvance
    marks ordinary starts names sample
  obtain ⟨O, accepted, continued, taylor, retainsOrdinary, anchor, cuts, grows, keeps⟩ :=
    S.replyOnOffer step regime prepare coherence B' angular carried
      ⟨Q.refines_refl, fun _ h => h, le_rfl, le_rfl⟩ rfl (contextFits Q).2.2.2.2.2.2.2.2.2.1
      responseFlags advance offer later ordinary
  let transferred := O.onInputTests sameTest rfl seed
  let restored := restoreResponse (rates := rates) (growth := regular) transferred
  have restoredOffer :
      (S.reservedOffers step regime prepare coherence V).accepts Q ι restored.family restored.evaluation := by
    obtain ⟨q, paid, joins, enough, ⟨admittedNative⟩⟩ := accepted
    refine ⟨q, paid, joins, enough, ⟨{ admittedNative with comparisons := ?_ }⟩⟩
    intro e used
    obtain ⟨entry, present, same⟩ := admittedNative.comparisons e used
    exact ⟨entry, List.mem_append_left _ present, same⟩
  refine ⟨restored, restoredOffer, familyAdmittedAt_ofTests continued rfl, taylor,
    fun i => ?_, fun i => ?_, cuts, fun L ext => restoreResponse_growth transferred L _ (grows L ext), ?_⟩
  · exact (retainsOrdinary i).trans (congrArg PacketTest.ordinary (congrFun sameTest i).symm)
  · exact (congrArg PacketTest.workingAnchor (congrFun sameTest i)).le.trans (anchor i)
  · constructor
    · intro i j
      exact (keeps.1 i j).trans (congrArg (fun T => T.geometry.epsilon j) (congrFun sameTest i).symm)
    · intro i sign j u ho ha
      have before : ((read.test i).geometry.room sign j).start < u := congrFun sameTest i ▸ ha
      exact (keeps.2 i sign j u ho before).trans
        (congrArg (fun T => (T.geometry.room sign j).good u) (congrFun sameTest i).symm)

#print axioms replyOnOffer
#print axioms nativeResponses

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
