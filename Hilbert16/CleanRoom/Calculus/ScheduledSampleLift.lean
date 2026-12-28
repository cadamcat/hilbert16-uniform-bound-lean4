import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledFittedReply
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawRealAxisTests
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleInput
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The lift of an actual native sample on the scheduled member

The chosen family is evaluated on the earlier fitted room and
restricted to its original working start. Each lifted sample is
recorded on the enlarged supply with its actual marks, its native
history and its bound for every paid request.
Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1354`;
`04-calculus.tex:34–77,223–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped Topology
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth} (S : ScheduledNativePlan ctx P near)
  (advance : ScheduledNativeState.Continues ctx P) (regime : PacketRegimeWitness Out) (prepare : S.Rebases advance)
  {order : ℕ} (level : order = ctx.coherenceOrder) (coherence : PacketCoherence Out order S.fitted)
  (samples : PacketAvailability.ContinuesStates (ScheduledSampleState.Recorded ctx P))

local notation "D" => S.datum advance regime prepare order coherence

include level samples in
set_option maxHeartbeats 6000000 in
theorem liftOfOffer {V : RoomComplexPathSupply C ctx} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (atMarks : ReadsAtMarks ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (ctx.plan R).working ι), ctx.familyRooms R ι A →
      A.InAngularRooms ∧ ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (rooms : SupplyRooms Out (D))
    (accepts : DatumEvaluationRooms Out (D))
    {R Q q : PacketRequest m n k b} (ready : V.ready (S.native R) q)
    (enough : (ctx.plan q).working.taylorOrder ≤ (S.fitted Q).working.taylorOrder) {ι : Type}
    (A : ControlledPacketTests F b ((D).plan Q).working ι)
    (inRoomsA : A.InAngularRooms) (heldA : ctx.carrier.Carries A)
    (E : ∀ i, PacketEvaluation Out (A.test i)) (offer : NativeSampleAtAnchor V q A fun i => S.same.symm.flag (E i).flag)
    (atoms : List (PacketAtom Out)) (enoughJets : order ≤ (S.fitted R).working.jetOrder)
    (μ : VanishingModulus)
    (again : ∀ {κ : Type} (B : ControlledPacketTests F b (S.fitted R).working κ)
      (G : ∀ i, PacketEvaluation Out (B.test i)),
      MarkedHistories (data := D) mark R B G → accepts.accepts R κ B G) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, SamplePoints (data := D) (Q := Q) R A E atoms μ H points →
        MarkedLift mark rooms accepts R A E atoms points K := by
  let N := S.native R
  let W := (S.fitted R).working
  let M := (ctx.plan N).working
  let earlier := replyReferenceRequest W (S.reserve R) (S.reserve_nonnegative R)
  let workingFit := refines_replyReference W (S.reserve_nonnegative R)
  have fitM : earlier.Refines M :=
    (planOnReservedNativeAnchorRoom_controls (S.firstPlan R) ctx (S.reserve R) (S.reserve_nonnegative R)).2.1
  have sameRoom : M.ordinary = W.ordinary := rfl
  have joinsM : M.retainedJoins = W.retainedJoins := ctx.availability.initial_joins N
  obtain ⟨far, common, atFree⟩ := atMarks A inRoomsA heldA fun i => S.same.symm.flag (E i).flag
  obtain ⟨K, H, names, lift⟩ := offer.marked_lifts marked ready enough []
    ((level.symm.le.trans enoughJets).trans fitM.2.2.2.2.2.2.2.2.1) μ
  let factor := fullRoomTaylorFactor M.taylorOrder (K.constant ^ 2 + 1)
  have positive : 0 < factor := zero_lt_one.trans_le (fullRoomTaylorFactor_one_le _ _)
  let K' : ComplexPathLiftControl :=
    { K with constant := factor * K.constant, constant_positive := mul_pos positive K.constant_positive }
  refine ⟨K', ⟨H.comparisons ++ far.comparisons⟩, fun e held => (List.mem_append.mp held).elim (names e) fun held =>
    (common e held).mem_threshold A, fun points at_points => ?_⟩
  -- the bands of the listed atoms contain the samples
  have band (i : ι) (a : PacketAtom Out) (ha : a ∈ atoms) {sign : Bool} {j : Fin m} (uses : UsesBand a sign j) :
      points i ∈ ((A.test i).geometry.room sign j).domain :=
    band_of_occurrence (at_points.inside i a ha) (at_points.occurs i a ha) uses
  obtain ⟨L₀, req, room, _, before, carriedL, marks, zero, affine⟩ := lift points at_points.anchor
    (fun i j a pos le => at_points.jets i j a pos le)
    (fun i d hd => at_points.ready i d (List.mem_append_left _ hd))
    (fun _ _ none => (List.not_mem_nil none).elim) (fun _ _ none => (List.not_mem_nil none).elim)
    at_points.nonreal at_points.incident (fun i => sameRoom ▸ at_points.ordinary i)
  have fit : earlier.Refines (ctx.plan L₀.request).working := by
    rw [req]
    exact fitM
  -- the answer on the lifted family
  let nativeEarlier : ControlledPacketTests F b earlier ι := fullRoomWeakenFamily L₀.family fit K.constant L₀.common_bound
  let admitted : ControlledPacketTests F b earlier ι := testsOnRealAxis nativeEarlier
  let B := admitted.weaken workingFit rfl
  obtain ⟨angularL, heldL⟩ := contextRooms _ _ _ (V.rooms.family_of _ _ _ room)
  have angular₀ : nativeEarlier.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angularL
  have angular : admitted.InAngularRooms := testsOnRealAxis_angular angular₀
  have held₀ : ctx.carrier.Carries nativeEarlier := CarriedFamily.weaken heldL fit (fun _ => rfl)
  have held : ctx.carrier.Carries admitted := testsOnRealAxis_carried held₀
  let flags₀ (i : ι) : PacketFlagEvaluation Out (nativeEarlier.test i) := S.same.flag (weakenFlag (L₀.evaluation i).flag fit)
  let earlyFlags (i : ι) : PacketFlagEvaluation Out (admitted.test i) := { flags₀ i with }
  let flags (i : ι) : PacketFlagEvaluation Out (B.test i) := weakenFlag (earlyFlags i) workingFit
  obtain ⟨G, bounds, lifts, grows⟩ := S.fittedEvaluation R admitted angular held flags
  have contextLift (i : ι) : (G i).lift = (L₀.evaluation i).lift := lifts i
  let E' (i : ι) : PacketEvaluation Out (B.test i) := evaluationAtSample main backgrounds (G i) (E i)
  -- the points in the lifted rooms
  have past (i : ι) : (L₀.family.test i).workingAnchor - W.backstep < (points i).re :=
    (sub_lt_self _ W.backstep_positive).trans_le (L₀.anchor i)
  have inRooms (i : ι) (sign : Bool) (j : Fin m) (here : points i ∈ ((A.test i).geometry.room sign j).domain) :
      points i ∈ ((B.test i).geometry.room sign j).domain :=
    (admitted.test i).mem_weaken_domain workingFit
      ((L₀.family.test i).mem_weaken_domain fit (before.bands i sign j (offer.inside i sign j (points i) (at_points.anchor i) here))
        ((sub_lt_self _ earlier.backstep_positive).trans_le (L₀.anchor i))) (past i)
  have domains (i : ι) : points i ∈ (B.test i).ordinary.domain ∧ points i ∈ (B.test i).path.domain := by
    obtain ⟨sign, j, here⟩ := at_points.incident i
    have moved := inRooms i sign j here
    exact ⟨((B.test i).room_ordinary_range moved).1, (B.test i).geometry.path_domain sign j moved⟩
  have nativeInput (i : ι) : (offer.native.test i).input (points i) = (A.test i).input (points i) := by
    unfold PacketTest.input
    rw [offer.free i, offer.ordinary i]
  have input (i : ι) : (B.test i).input (points i) = (A.test i).input (points i) :=
    (L₀.input i).trans (nativeInput i)
  have markedEvaluation (i : ι) : (G i).lift = mark (A.test i).path.freeLog :=
    (contextLift i).trans ((marks i).trans (by rw [offer.free i]))
  have bandGerms (i : ι) (a : PacketAtom Out) (ha : a ∈ atoms) (sign : Bool) (j : Fin m) (uses : UsesBand a sign j) :
      SameGermAt a.function ((E i).lift sign j) ((G i).lift sign j) ((A.test i).input (points i)) := by
    rw [markedEvaluation i]
    exact (atFree i sign j (points i) (band i a ha uses) fun d hd => at_points.ready i d (List.mem_append_right _ hd)).atom
      a uses
  have reads (i : ι) (a : PacketAtom Out) (ha : a ∈ atoms) := evaluationAtSample_reads main backgrounds (G i) (E i) a
    (bandGerms i a ha) (input i).symm (domains i).1 (domains i).2 (inRooms i) (at_points.inside i a ha)
  let current (i : ι) : PacketPathState Out :=
    ⟨W, B.reindex fun _ => i, fun _ => G i, bounds.reindex fun _ => i⟩
  have recorded (i : ι) : ScheduledSampleState.Recorded ctx P (current i) := by
    obtain ⟨a, working, _⟩ := S.atPlan R
    have request : (L₀.supply.state (L₀.history i)).request = (ctx.plan L₀.request).working := L₀.history_request i
    refine ⟨L₀.supply, carriedL, ⟨current i, L₀.history i, ?_, ?_, a, working.symm, ?_, ?_, ?_, ?_⟩, rfl⟩
    · refine polynomialStateOnContext_of_heq request (L₀.history_test i) (L₀.history_lifts i) ?_
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, le_rfl, (L₀.family.test i).commonStart_le_weakenCut (workingFit.trans fit),
        contextLift i, fun _ => rfl, fun _ _ _ _ => rfl⟩
    · exact fun Q small => framePolyLabelGrowth_reindex B G (fun _ => i) Q _ (grows Q small)
    · rw [request]
      exact HeldAngleFit.of_controls (ControlFit.of_refines (workingFit.trans fit))
    · rw [request, req]
      exact joinsM
    · exact state_read request (L₀.history_test i)
        (fun _ T => (B.test i).geometry.sidePower ≤ T.geometry.sidePower) le_rfl
    · exact fun t inside => ctx.ordinary_room N t inside
  let supply := S.sampleSupply advance samples
  let history (i : ι) : supply.History := Sum.inr ⟨current i, recorded i⟩
  have stored (i : ι) : (supply.state (history i)).request = (S.fitted R).working ∧
      HEq ((supply.state (history i)).family.test ()) (B.test i) ∧
        ((supply.state (history i)).evaluation ()).lift = (G i).lift := ⟨rfl, HEq.rfl, rfl⟩
  have supplyGrowth : AvailabilityLabelGrowth supply growth := S.sampleGrowth advance samples
  have supplyCarried : CarriedHistories D supply := S.sampleCarried advance regime prepare order coherence samples
  have foot (i : ι) : (((points i).re : ℝ) : ℂ) ∈ (L₀.family.test i).ordinary.domain := by
    have late : (L₀.family.test i).geometry.commonStart < (points i).re := by
      rw [(L₀.family.test i).geometry_backstep]
      exact (sub_lt_self _ (ctx.plan L₀.request).working.backstep_positive).trans_le (L₀.anchor i)
    exact L₀.family.ordinary_forward_strip i _ (by simpa using late)
      (by rw [(L₀.family.test i).geometry_backstep] at late; simpa using late.le)
      (by simpa using (L₀.family.test i).ordinary.halfWidth_positive)
  let L : ComplexPacketLiftFamily («D» := D) A E atoms points K' := {
    request := R
    family := B
    evaluation := E'
    covers := fun _ held => (List.not_mem_nil held).elim
    order := enoughJets
    supply := supply
    history := history
    history_request := fun i => (stored i).1
    history_test := fun i => (stored i).2.1
    history_lifts := fun i => (stored i).2.2
    freeLog := fun i => (L₀.freeLog i).trans (offer.free i)
    jets := fun i => by
      obtain ⟨_, value, jets⟩ := L₀.jets i
      refine ⟨((L₀.freeLog i).trans (offer.free i)).symm, ?_, fun a le j => ?_⟩
      · exact (congrFun (offer.ordinary i) (points i)).symm.trans value
      · have axis := ordinaryOnRealAxis_jet (L₀.family.test i).ordinary (foot i) j a
        have native := jets a (le.trans level.le) j
        rw [offer.reference i] at native
        exact native.trans axis.symm
    input := input
    anchor := L₀.anchor
    ready := L₀.ready
    common_bound := by
      change fullRoomTaylorFactor (ctx.plan L₀.request).working.taylorOrder (K.constant ^ 2 + 1) * K.constant ≤ _
      rw [req]
    small_jets := L₀.small_jets
    geometry_error := L₀.geometry_error
    polylog_bound := L₀.polylog_bound
    buffer_bound := L₀.buffer_bound
    domains := fun i a ha => (reads i a ha).1
    germs := fun i a ha => (reads i a ha).2 }
  have zeros (i : ι) (j : Fin n) (vanish : ∀ z, (A.test i).ordinary.value z j = 0) :
      (∀ z, (B.test i).ordinary.value z j = 0) ∧ ∀ u, (B.test i).ordinary.real_reference u j = 0 := by
    have value := (zero i j (by rw [offer.ordinary i]; exact vanish)).1
    exact ⟨value, ordinaryOnRealAxis_zero (L₀.family.test i).ordinary value⟩
  have constraints (i : ι) (d : ℕ) (T : Fin d → Fin n → ℝ)
      (held : ∀ z, OrdinaryConstraint b T ((A.test i).ordinary.value z)) :
      (∀ z, OrdinaryConstraint b T ((B.test i).ordinary.value z)) ∧
        ∀ u, OrdinaryConstraint b T (fun j => ((B.test i).ordinary.real_reference u j : ℂ)) := by
    have value := (affine i d T (by rw [offer.ordinary i]; exact held)).1
    exact ⟨value, ordinaryOnRealAxis_affine (L₀.family.test i).ordinary value⟩
  have chartHeld : carrier.Carries admitted := S.carries held
  have admittedWorking : FamilyAdmittedAt carrier B (S.reserve R) :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines workingFit (fun _ => rfl) angular,
      CarriedFamily.weaken chartHeld workingFit (fun _ => rfl),
      PreparedBefore.ofLiteral (S.reserve_nonnegative R) admitted ⟨angular, chartHeld⟩ workingFit⟩
  have accepted : MarkedHistories (data := D) mark R B E' :=
    ⟨fun i => (markedEvaluation i).trans (congrArg mark (L.freeLog i).symm),
      admittedWorking.1, admittedWorking.2.1,
      fun i _ value => ordinaryOnRealAxis_zero (L₀.family.test i).ordinary value,
      fun i _ _ value => ordinaryOnRealAxis_affine (L₀.family.test i).ordinary value,
      supply, history, supplyCarried, supplyGrowth, stored⟩
  exact ⟨L, rfl, rooms.selected_angular R ι B admittedWorking (fun i => (E' i).flag),
    again B E' accepted, ⟨supplyGrowth, inRooms⟩, supplyCarried, markedEvaluation, zeros, constraints⟩


#print axioms liftOfOffer

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
