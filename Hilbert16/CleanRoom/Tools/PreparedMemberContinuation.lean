import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeHistories
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeSampleSupply
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ReplyKeepsJoins
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.CleanRoom.Tools.JointLawExactPlanJoins
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialReplySampleHistory
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawRealAxisTests
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawSampleOnExistingHistory
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawWeakenedHistorySupply
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.JointLawWorkingReplyOnOrdinaryRoom
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleAdmission
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleInput
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleReading
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The prepared complex continuation of selected member data -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section


namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem admits_of_same_tests (D : PacketData C) (R : PacketRequest m n k b) {ι : Type}
    {A B : ControlledPacketTests F b (D.plan R).working ι} (admitted : D.Admits R A)
    (same : A.test = B.test) : D.Admits R B := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ControlledPacketTests.InAngularRooms at *
    rw [← same]
    exact admitted.1
  · have carried := admitted.2.1
    refine ⟨fun i => congrFun same i ▸ carried.tuned i,
      fun i => congrFun same i ▸ carried.side_power i,
      fun i => congrFun same i ▸ carried.references i, ?_⟩
    have taylor := carried.taylor
    unfold OrdinaryTaylorControl at taylor ⊢
    rwa [same] at taylor
  · obtain ⟨nonnegative, ⟨earlier⟩⟩ := admitted.2.2
    exact ⟨nonnegative, ⟨⟨earlier.reference, earlier.admitted,
      fun i => (congrFun same i).symm.trans (earlier.reads i)⟩⟩⟩

/-- A room service can retain the earlier admission on the actual working tests. -/
def SupplyRooms.ofAdmissions (D : PacketData C)
    (room : ∀ R ι (A : ControlledPacketTests F b (D.plan R).working ι), D.Admits R A → D.familyRooms R ι A) :
    SupplyRooms C D where
  holds R ι tests := ∃ A : ControlledPacketTests F b (D.plan R).working ι, A.test = tests ∧ D.Admits R A
  family_of R ι A := fun ⟨_, same, earlier⟩ => room R ι A (admits_of_same_tests D R earlier same)
  selected_angular _ _ A earlier _ := ⟨A, rfl, earlier⟩

#print axioms SupplyRooms.ofAdmissions


end Hilbert16.InversePackets.DatumEstimates
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped Topology
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}
  {data : PacketData C}

/-- An angular evaluated family which the chart of the data carries
may reuse its actual continued histories. Its total real references must respect the identities of
the corresponding ordinary functions.
Sources: 03-separation.tex:91–112,142–172,1211–1287;
04-calculus.tex:34–77,223–241,695–713,751–817. -/
def ReservedExistingSampleHistories (Q : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) : Prop :=
  A.InAngularRooms ∧ data.carrier.Carries A ∧
  (∀ i j, (∀ z, (A.test i).ordinary.value z j = 0) →
    ∀ u, (A.test i).ordinary.real_reference u j = 0) ∧
  (∀ i d (M : Fin d → Fin n → ℝ),
    (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
    ∀ u, OrdinaryConstraint b M (fun j => ((A.test i).ordinary.real_reference u j : ℂ))) ∧
  ∃ (supply : PacketAvailability C data.plan) (history : ι → supply.History),
    AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound ∧
    ∀ i, (supply.state (history i)).request = (data.plan Q).working ∧
      HEq ((supply.state (history i)).family.test ()) (A.test i) ∧
      ((supply.state (history i)).evaluation ()).lift = (E i).lift

/-- Admit the original offers together with the angular evaluations
already carried by continued histories. -/
def reservedEvaluationRoomsWithExistingHistories (V : DatumEvaluationRooms C data) : DatumEvaluationRooms C data where
  accepts Q ι A E := V.accepts Q ι A E ∨ ReservedExistingSampleHistories Q A E

/-- The conclusion of a lift for packet data whose later use needs neither the marks nor the paths of the lifts: the
lifted family at the output request, in its rooms and accepted again, with the identities of the ordinary values.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:223–241,695–713,751–817`. -/
def ReservedAcceptedLift (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data) (R : PacketRequest m n k b)
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (atoms : List (PacketAtom C)) (points : ι → ℂ)
    (K : ComplexPathLiftControl) : Prop :=
  ∃ L : ComplexPacketLiftFamily A E atoms points K,
    L.request = R ∧ rooms.familyRoom L.request ι L.family ∧ accepts.accepts L.request ι L.family L.evaluation ∧
    LiftedPrefix L ∧
    (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
      (∀ z, (L.family.test i).ordinary.value z j = 0) ∧ ∀ u, (L.family.test i).ordinary.real_reference u j = 0) ∧
    ∀ i (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
      (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
      ∀ u, OrdinaryConstraint b M (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ))

namespace PreparedAnsweredSetup

variable {Ctx : PacketData C} {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

/-- The states which the new scalar has on the histories of a lifted context. -/
def onHistories (_ : PreparedAnsweredSetup Ctx P) (V : PacketPathSupply C Ctx) (state : PacketPathState Out) : Prop :=
  ∃ h : PreparedAnsweredHistory V P, h.state = state

theorem onHistories_continue (V : PacketPathSupply C Ctx) (carried : CarriedHistories Ctx V) :
    PacketAvailability.ContinuesStates (S.onHistories V) := by
  rintro _ ⟨h, rfl⟩ R later _
  obtain ⟨reached, base, collars, window⟩ := h.continues S.same carried R later
  exact ⟨reached.state, ⟨reached, rfl⟩, base,
    fun sign j held adjacent z present _ => collars sign j held adjacent present, window⟩

/-- The histories of the new scalar together with those on a lifted context. -/
def liftedSupply (V : PacketPathSupply C Ctx) (carried : CarriedHistories Ctx V) : PacketAvailability Out S.plan :=
  S.supply.withContinuedStates (S.onHistories V) (S.onHistories_continue V carried)

theorem liftedSupply_growth (V : PacketPathSupply C Ctx) (carried : CarriedHistories Ctx V) :
    AvailabilityLabelGrowth (S.liftedSupply V carried) growth := by
  refine PacketAvailability.withContinuedStates_growth S.supply (S.onHistories_continue V carried)
    S.states.availability_growth ?_
  rintro _ ⟨h, rfl⟩ L fits
  exact h.measured L fits


private abbrev preparedMemberState {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation Out (A.test i))
    (bounds : DifferentiatedPacketBounds A E) (i : ι) : PacketPathState Out :=
  ⟨W, A.reindex fun _ => i, fun _ => E i, bounds.reindex fun _ => i⟩

private theorem onFittedFamily (P : PreparedScalarAnswers Ctx.carrier Out growth)
    (selected : P.Answer) {W : PacketRequest m n k b} (working : P.working selected = W)
    {reserve : ℝ} (sameReserve : P.reserve selected = reserve) (positive : 0 ≤ reserve)
    {ι : Type} (B : ControlledPacketTests F b (replyReferenceRequest W reserve positive) ι)
    (angular : B.InAngularRooms) (held : Ctx.carrier.Carries B) :
    let A := B.weaken (refines_replyReference W positive) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ (E : ∀ i, PacketEvaluation Out (A.test i)) (_ : DifferentiatedPacketBounds A E),
        (∀ i, (E i).lift = (seed i).lift) ∧
          ∀ Q, Q.Refines W → PacketLabelGrowth A E Q (growth Q) := by
  subst W
  subst reserve
  dsimp only
  intro seed
  obtain ⟨O, same, _, grows, _⟩ := P.reply selected ι B angular held seed
  have moved {A : ControlledPacketTests F b (P.working selected) ι} (eq : A = P.reading selected B)
      (E : ∀ i, PacketEvaluation Out (A.test i)) (bounds : DifferentiatedPacketBounds A E)
      (lifts : ∀ i sign j, (E i).lift sign j = (seed i).lift sign j)
      (measured : ∀ Q, Q.Refines (P.working selected) → PacketLabelGrowth A E Q (growth Q)) :
      ∃ (E : ∀ i, PacketEvaluation Out ((P.reading selected B).test i))
        (_ : DifferentiatedPacketBounds (P.reading selected B) E),
        (∀ i, (E i).lift = (seed i).lift) ∧
          ∀ Q, Q.Refines (P.working selected) → PacketLabelGrowth (P.reading selected B) E Q (growth Q) := by
    cases eq
    exact ⟨E, bounds, fun i => funext fun sign => funext (lifts i sign), measured⟩
  exact moved same O.evaluation O.bounds O.lifts grows

private theorem reservedAnsweredMember (P : PreparedScalarAnswers Ctx.carrier Out growth)
    (selected : P.Answer) {W : PacketRequest m n k b} (working : P.working selected = W)
    {V : PacketPathSupply C Ctx} {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation Out (A.test i)} (bounds : DifferentiatedPacketBounds A E)
    (grows : ∀ R, R.Refines W → PacketLabelGrowth A E R (growth R)) (i : ι) (native : V.History)
    (fit : ControlFit W (V.state native).request) (joins : (V.state native).request.retainedJoins = W.retainedJoins)
    (origin : PolynomialStateOnContext (preparedMemberState A E bounds i) ((V.state native).family.test ())
      ((V.state native).evaluation ()).lift) :
    ∃ h : PreparedAnsweredHistory V P, h.state = preparedMemberState A E bounds i ∧ h.native = native := by
  subst W
  exact ⟨⟨selected, _, _, _, native, fit, joins, origin, fun Q small =>
    framePolyLabelGrowth_reindex A E (fun _ => i) Q _ (grows Q small)⟩, rfl, rfl⟩

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (level : order = Ctx.coherenceOrder) (coherence : PacketCoherence Out order S.plan)

include level in
set_option maxHeartbeats 6000000 in
/-- An admitted evaluation of the context on the same inputs lifts the evaluated family of the new scalar at the
chosen samples. Source: `03-separation.tex:78–112,142–172,187–205,1211–1287`;
`04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/
theorem liftOfReservedOffer_marked {V : RoomComplexPathSupply C Ctx} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (rooms : SupplyRooms Out (S.datum regime prepare order coherence))
    (accepts : DatumEvaluationRooms Out (S.datum regime prepare order coherence))
    {R Q q : PacketRequest m n k b} (ready : V.ready (S.native R) q)
    (enough : (Ctx.plan q).working.taylorOrder ≤ (S.plan Q).working.taylorOrder) {ι : Type}
    (A : ControlledPacketTests F b ((S.datum regime prepare order coherence).plan Q).working ι)
    (inRoomsA : A.InAngularRooms) (heldA : Ctx.carrier.Carries A)
    (E : ∀ i, PacketEvaluation Out (A.test i)) (offer : NativeSampleAtAnchor V q A fun i => S.same.symm.flag (E i).flag)
    (atoms : List (PacketAtom Out)) (enoughJets : order ≤ (S.plan R).working.jetOrder)
    (μ : VanishingModulus)
    (again : ∀ {κ : Type} (B : ControlledPacketTests F b (S.plan R).working κ)
      (G : ∀ i, PacketEvaluation Out (B.test i)),
      MarkedHistories (data := S.datum regime prepare order coherence) mark R B G → accepts.accepts R κ B G) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, SamplePoints (data := S.datum regime prepare order coherence) (Q := Q) R A E atoms μ H points →
        MarkedLift mark rooms accepts R A E atoms points K := by
  let N := S.native R
  let W := (S.plan R).working
  let M := (Ctx.plan N).working
  let earlier := replyReferenceRequest W (S.reserve R) (S.reserve_nonnegative R)
  let workingFit := refines_replyReference W (S.reserve_nonnegative R)
  have fitM : earlier.Refines M :=
    (planOnReservedNativeAnchorRoom_controls (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)).2.1
  have sameRoom : M.ordinary = W.ordinary := rfl
  have joinsM : M.retainedJoins = W.retainedJoins := Ctx.availability.initial_joins N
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
  have fit : earlier.Refines (Ctx.plan L₀.request).working := by
    rw [req]
    exact fitM
  -- the answer on the lifted family
  let nativeEarlier : ControlledPacketTests F b earlier ι := fullRoomWeakenFamily L₀.family fit K.constant L₀.common_bound
  let admitted : ControlledPacketTests F b earlier ι := testsOnRealAxis nativeEarlier
  let B := admitted.weaken workingFit rfl
  obtain ⟨angularL, heldL⟩ := contextRooms _ _ _ (V.rooms.family_of _ _ _ room)
  have angular₀ : nativeEarlier.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angularL
  have angular : admitted.InAngularRooms := testsOnRealAxis_angular angular₀
  have held₀ : Ctx.carrier.Carries nativeEarlier := CarriedFamily.weaken heldL fit (fun _ => rfl)
  have held : Ctx.carrier.Carries admitted := testsOnRealAxis_carried held₀
  let flags₀ (i : ι) : PacketFlagEvaluation Out (nativeEarlier.test i) := S.same.flag (weakenFlag (L₀.evaluation i).flag fit)
  let earlyFlags (i : ι) : PacketFlagEvaluation Out (admitted.test i) := { flags₀ i with }
  let flags (i : ι) : PacketFlagEvaluation Out (B.test i) := weakenFlag (earlyFlags i) workingFit
  obtain ⟨selected, working, sameReserve⟩ := S.plan_working R
  obtain ⟨G, bounds, lifts, grows⟩ := onFittedFamily P selected working sameReserve (S.reserve_nonnegative R)
    admitted angular held flags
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
  -- the histories on the lifted context
  have histories (i : ι) : ∃ h : PreparedAnsweredHistory L₀.supply P,
      h.state = preparedMemberState B G bounds i ∧ h.native = L₀.history i := by
    have request : (L₀.supply.state (L₀.history i)).request = (Ctx.plan L₀.request).working := L₀.history_request i
    refine reservedAnsweredMember P selected working bounds grows i (L₀.history i) ?_ ?_ ?_
    · rw [request]
      exact ControlFit.of_refines (workingFit.trans fit)
    · rw [request, req]
      exact joinsM
    · refine polynomialStateOnContext_of_heq request (L₀.history_test i) (L₀.history_lifts i) ?_
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, le_rfl, (L₀.family.test i).commonStart_le_weakenCut (workingFit.trans fit), contextLift i,
        fun _ => rfl, fun _ _ _ _ => rfl⟩
  choose h state native using histories
  have withinNative (i : ι) : (h i).NativeBounds := by
    constructor
    · rw [state i, native i]
      exact state_read (L₀.history_request i) (L₀.history_test i)
        (fun _ T => (B.test i).geometry.sidePower ≤ T.geometry.sidePower) le_rfl
    · intro t inside
      rw [state i] at inside
      exact Ctx.ordinary_room N t inside
  let supply : PacketAvailability Out S.plan := S.nativeBoundedLiftedSupply L₀.supply carriedL
  let history (i : ι) : supply.History :=
    S.nativeBoundedLiftedHistory L₀.supply carriedL (h i) (withinNative i)
  have stored (i : ι) : (supply.state (history i)).request = (S.plan R).working ∧
      HEq ((supply.state (history i)).family.test ()) (B.test i) ∧
        ((supply.state (history i)).evaluation ()).lift = (G i).lift := by
    have exactState : supply.state (history i) = (h i).state :=
      S.nativeBoundedLiftedHistory_state L₀.supply carriedL (h i) (withinNative i)
    rw [exactState, state i]
    exact ⟨rfl, HEq.rfl, rfl⟩
  have supplyGrowth : AvailabilityLabelGrowth supply growth := S.nativeBoundedLiftedSupply_growth L₀.supply carriedL
  have supplyCarried : CarriedHistories (S.datum regime prepare order coherence) supply :=
    S.nativeBoundedLiftedSupply_carried L₀.supply carriedL regime prepare order coherence
  have foot (i : ι) : (((points i).re : ℝ) : ℂ) ∈ (L₀.family.test i).ordinary.domain := by
    have late : (L₀.family.test i).geometry.commonStart < (points i).re := by
      rw [(L₀.family.test i).geometry_backstep]
      exact (sub_lt_self _ (Ctx.plan L₀.request).working.backstep_positive).trans_le (L₀.anchor i)
    exact L₀.family.ordinary_forward_strip i _ (by simpa using late)
      (by rw [(L₀.family.test i).geometry_backstep] at late; simpa using late.le)
      (by simpa using (L₀.family.test i).ordinary.halfWidth_positive)
  let L : ComplexPacketLiftFamily (D := S.datum regime prepare order coherence) A E atoms points K' := {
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
      change fullRoomTaylorFactor (Ctx.plan L₀.request).working.taylorOrder (K.constant ^ 2 + 1) * K.constant ≤ _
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
  have earlierBox (t : Space n) (inside : (fun j => (t j : ℂ)) ∈ earlier.ordinary.larger) :
      t ∈ C.ordinaryDomain := Ctx.ordinary_room N t inside
  have chartHeld : S.chart.Carries admitted := (Ctx.carrier.onFrame_carries S.same admitted earlierBox).mpr held
  have admittedWorking : FamilyAdmittedAt S.chart B (S.reserve R) :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines workingFit (fun _ => rfl) angular,
      CarriedFamily.weaken chartHeld workingFit (fun _ => rfl),
      PreparedBefore.ofLiteral (S.reserve_nonnegative R) admitted ⟨angular, chartHeld⟩ workingFit⟩
  have accepted : MarkedHistories (data := S.datum regime prepare order coherence) mark R B E' :=
    ⟨fun i => (markedEvaluation i).trans (congrArg mark (L.freeLog i).symm),
      admittedWorking.1, admittedWorking.2.1,
      fun i _ value => ordinaryOnRealAxis_zero (L₀.family.test i).ordinary value,
      fun i _ _ value => ordinaryOnRealAxis_affine (L₀.family.test i).ordinary value,
      supply, history, supplyCarried, supplyGrowth, stored⟩
  exact ⟨L, rfl, rooms.selected_angular R ι B admittedWorking (fun i => (E' i).flag),
    again B E' accepted, ⟨supplyGrowth, inRooms⟩, supplyCarried, markedEvaluation, zeros, constraints⟩

include level in
/-- The selected native lift also supplies the ordinary continuation receipt. -/
theorem liftOfReservedOffer {V : RoomComplexPathSupply C Ctx} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (rooms : SupplyRooms Out (S.datum regime prepare order coherence))
    (offers : DatumEvaluationRooms Out (S.datum regime prepare order coherence))
    {R Q q : PacketRequest m n k b} (ready : V.ready (S.native R) q)
    (enough : (Ctx.plan q).working.taylorOrder ≤ (S.plan Q).working.taylorOrder) {ι : Type}
    (A : ControlledPacketTests F b ((S.datum regime prepare order coherence).plan Q).working ι)
    (inRoomsA : A.InAngularRooms) (heldA : Ctx.carrier.Carries A)
    (E : ∀ i, PacketEvaluation Out (A.test i)) (offer : NativeSampleAtAnchor V q A fun i => S.same.symm.flag (E i).flag)
    (atoms : List (PacketAtom Out)) (enoughJets : order ≤ (S.plan R).working.jetOrder)
    (μ : VanishingModulus) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, SamplePoints (data := S.datum regime prepare order coherence) (Q := Q) R A E atoms μ H points →
        ReservedAcceptedLift rooms
          (reservedEvaluationRoomsWithExistingHistories offers) R A E atoms points K := by
  let accepts := reservedEvaluationRoomsWithExistingHistories offers
  have again {κ : Type} (B : ControlledPacketTests F b (S.plan R).working κ)
      (G : ∀ i, PacketEvaluation Out (B.test i))
      (held : MarkedHistories (data := S.datum regime prepare order coherence) mark R B G) :
      accepts.accepts R κ B G := by
    obtain ⟨_, angular, carried, zero, affine, supply, history, _, growth, states⟩ := held
    exact Or.inr ⟨angular, carried, zero, affine, supply, history, growth, states⟩
  obtain ⟨K, H, names, samples⟩ := S.liftOfReservedOffer_marked regime prepare level coherence marked atMarks
    contextRooms main backgrounds rooms accepts ready enough A inRoomsA heldA E offer atoms enoughJets μ again
  refine ⟨K, H, names, fun points sample => ?_⟩
  obtain ⟨L, request, room, accepted, before, _, _, zero, affine⟩ := samples points sample
  exact ⟨L, request, room, accepted, before, zero, affine⟩

#print axioms liftOfReservedOffer_marked
#print axioms liftOfReservedOffer

end PreparedAnsweredSetup
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft


namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.ExponentialMonomial
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}
  {R Q : PacketRequest m n k b} {ι : Type}

theorem reservedLiftsOnWeakenedEvaluation
    (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (fit : (data.plan R).working.Refines (data.plan Q).working)
    (covers : A.Covers (data.plan R).comparisons)
    (order : data.coherenceOrder ≤ (data.plan R).working.jetOrder)
    (supply : PacketAvailability C data.plan) (history : ι → supply.History)
    (growth : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound)
    (requests : ∀ i, (supply.state (history i)).request = (data.plan R).working)
    (tests : ∀ i, HEq ((supply.state (history i)).family.test ()) ((A.test i).weaken fit))
    (marks : ∀ i, ((supply.state (history i)).evaluation ()).lift = (E i).lift)
    (atoms : List (PacketAtom C)) :
    ∃ K : ComplexPathLiftControl, ∀ points : ι → ℂ,
      (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, A.threshold.Ready (A.test i).path (points i).re) →
      (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
      ∃ L : ComplexPacketLiftFamily A E atoms points K, L.request = R ∧ LiftedPrefix L ∧
        HEq L.family (fullRoomWeakenFamily A fit A.commonBound le_rfl) ∧
        HEq L.evaluation (fullRoomWeakenEvaluation A fit A.commonBound le_rfl E) ∧
        (∀ i, (L.family.test i).ordinary.value = (A.test i).ordinary.value) ∧
        ∀ i, (L.family.test i).ordinary.real_reference = (A.test i).ordinary.real_reference := by
  let B := fullRoomWeakenFamily A fit A.commonBound le_rfl
  let G := fullRoomWeakenEvaluation A fit A.commonBound le_rfl E
  let K := ControlledPacketTests.complexSampleControl B
  refine ⟨K, fun points anchors ready domains => ?_⟩
  have past (i : ι) : (A.test i).workingAnchor - (data.plan R).working.backstep < (points i).re :=
    (sub_lt_self _ (data.plan R).working.backstep_positive).trans_le (anchors i)
  let L : ComplexPacketLiftFamily A E atoms points K := {
    request := R
    family := B
    evaluation := G
    covers := covers
    order := order
    supply := supply
    history := history
    history_request := requests
    history_test := tests
    history_lifts := marks
    freeLog := fun _ => rfl
    jets := fun _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
    input := fun _ => rfl
    anchor := anchors
    ready := ready
    common_bound := le_rfl
    small_jets := fun _ _ => le_rfl
    geometry_error := fun _ => le_rfl
    polylog_bound := B.polylog_bound
    buffer_bound := B.buffer_bound
    domains := fun i a used => PacketAtom.mem_domain_weaken (E i) fit a (domains i a used) (past i)
    germs := by
      intro i a used left right
      have mark := (fullRoomWeakenEvaluation_atom A fit A.commonBound le_rfl E i a).2.1
      let retained : RepresentativeAt a.function (a.evaluation (E i)).lift ((A.test i).input (points i)) :=
        ⟨right.representative, right.contains, right.same_lift.trans mark⟩
      exact left.same_germ retained }
  refine ⟨L, rfl, ⟨growth, ?_⟩, HEq.rfl, HEq.rfl, fun _ => rfl, fun _ => rfl⟩
  intro i sign j present
  exact (A.test i).mem_weaken_domain fit present (past i)

private abbrev reservedWithWeakenedHistories (supply : PacketAvailability C data.plan) : PacketAvailability C data.plan :=
  supply.withContinuedStates (fun state => ∃ h : WeakenedPacketHistory supply, h.state = state)
    (WeakenedPacketHistory.statesContinue (V := supply))

private theorem reservedWithWeakenedHistories_growth (supply : PacketAvailability C data.plan)
    (growth : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound) :
    AvailabilityLabelGrowth (reservedWithWeakenedHistories supply) data.uniform_forward_anchors.growthBound := by
  apply PacketAvailability.withContinuedStates_growth supply (WeakenedPacketHistory.statesContinue (V := supply)) growth
  intro state member U fit
  obtain ⟨h, rfl⟩ := member
  exact (growth h.native U (fit.trans h.paid.refines)).onFullRoomWeakening h.paid.refines

/-- An evaluated family with already continued input histories yields
a complex lift at the weaker ready output request. Its histories
continue from restrictions of the same original native states.
The construction chooses the common control on the complete weakened
family before reading the observations.
Sources: 03-separation.tex:91–112,142–172,191–205,1211–1287;
04-calculus.tex:34–77,95–158,223–241,695–713,751–817. -/
theorem reservedSampleLifts_onExistingHistories
    (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (fit : PaysFiniteRequest (data.plan R).working (data.plan Q).working)
    (joins : (data.plan Q).working.retainedJoins = (data.plan R).working.retainedJoins)
    (covers : A.Covers (data.plan R).comparisons)
    (order : data.coherenceOrder ≤ (data.plan R).working.jetOrder)
    (supply : PacketAvailability C data.plan) (history : ι → supply.History)
    (growth : AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound)
    (requests : ∀ i, (supply.state (history i)).request = (data.plan Q).working)
    (tests : ∀ i, HEq ((supply.state (history i)).family.test ()) (A.test i))
    (marks : ∀ i, ((supply.state (history i)).evaluation ()).lift = (E i).lift)
    (atoms : List (PacketAtom C)) :
    ∃ K : ComplexPathLiftControl, ∀ points : ι → ℂ,
      (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, A.threshold.Ready (A.test i).path (points i).re) →
      (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
      ∃ L : ComplexPacketLiftFamily A E atoms points K, L.request = R ∧ LiftedPrefix L ∧
        HEq L.family (fullRoomWeakenFamily A fit.refines A.commonBound le_rfl) ∧
        HEq L.evaluation (fullRoomWeakenEvaluation A fit.refines A.commonBound le_rfl E) ∧
        (∀ i, (L.family.test i).ordinary.value = (A.test i).ordinary.value) ∧
        ∀ i, (L.family.test i).ordinary.real_reference = (A.test i).ordinary.real_reference := by
  let view (i : ι) : WeakenedPacketHistory supply :=
    ⟨history i, (data.plan R).working, (requests i).symm ▸ fit, (congrArg PacketRequest.retainedJoins (requests i)).trans joins⟩
  let stored (i : ι) : (reservedWithWeakenedHistories supply).History :=
    Sum.inr ⟨(view i).state, ⟨view i, rfl⟩⟩
  have weakened (i : ι) :
      HEq (((reservedWithWeakenedHistories supply).state (stored i)).family.test ()) ((A.test i).weaken fit.refines) :=
    packetTest_weaken_heq (requests i) rfl (tests i) (view i).paid.refines fit.refines
  exact reservedLiftsOnWeakenedEvaluation A E fit.refines covers order (reservedWithWeakenedHistories supply) stored
    (reservedWithWeakenedHistories_growth supply growth) (fun _ => rfl) weakened marks atoms

theorem ReservedExistingSampleHistories.accepted_lifts {R Q : PacketRequest m n k b}
    {A : ControlledPacketTests F b (data.plan Q).working ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (existing : ReservedExistingSampleHistories Q A E) (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data)
    (paid : PaysFiniteRequest (data.plan R).working (data.plan Q).working)
    (earlier : ((data.plan R).working.familyAdmission (data.familyReserve R) (data.familyReserve_nonnegative R)).Refines
      (data.plan Q).working)
    (joins : (data.plan Q).working.retainedJoins = (data.plan R).working.retainedJoins)
    (covers : A.Covers (data.plan R).comparisons)
    (order : data.coherenceOrder ≤ (data.plan R).working.jetOrder) (atoms : List (PacketAtom C)) :
    ∃ K : ComplexPathLiftControl, ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, A.threshold.Ready (A.test i).path (points i).re) → (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
      ReservedAcceptedLift rooms (reservedEvaluationRoomsWithExistingHistories accepts) R A E atoms points K := by
  obtain ⟨angular, held, realZero, realAffine, supply, history, growth, states⟩ := existing
  obtain ⟨K, samples⟩ := reservedSampleLifts_onExistingHistories A E paid joins covers order supply history growth
    (fun i => (states i).1) (fun i => (states i).2.1) (fun i => (states i).2.2) atoms
  refine ⟨K, fun points anchors far domains => ?_⟩
  obtain ⟨L, req, kept, tests, eval, values, references⟩ := samples points anchors far domains
  have inside : L.family.InAngularRooms := by
    have weak : (fullRoomWeakenFamily A paid.refines A.commonBound le_rfl).InAngularRooms :=
      ControlledPacketTests.InAngularRooms.of_refines paid.refines (fun _ => rfl) angular
    cases req
    rw [eq_of_heq tests]
    exact weak
  have insideHeld : data.carrier.Carries L.family := by
    have weak : data.carrier.Carries (fullRoomWeakenFamily A paid.refines A.commonBound le_rfl) :=
      CarriedFamily.weaken held paid.refines fun _ => rfl
    cases req
    rw [eq_of_heq tests]
    exact weak
  have zero (i : ι) (j : Fin n) (old : ∀ z, (A.test i).ordinary.value z j = 0) :
      (∀ z, (L.family.test i).ordinary.value z j = 0) ∧ ∀ u, (L.family.test i).ordinary.real_reference u j = 0 := by
    rw [values i, references i]
    exact ⟨old, realZero i j old⟩
  have affine (i : ι) (d : ℕ) (M : Fin d → Fin n → ℝ)
      (old : ∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) :
      (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
        ∀ u, OrdinaryConstraint b M (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ)) := by
    rw [values i, references i]
    exact ⟨old, realAffine i d M old⟩
  have again : ReservedExistingSampleHistories L.request L.family L.evaluation := by
    refine ⟨inside, insideHeld, ?_, ?_, L.supply, L.history, kept.growth, fun i =>
      ⟨L.history_request i, L.history_test i, L.history_lifts i⟩⟩
    · intro i j hz
      have original (z : ℂ) := hz z
      rw [values i] at original
      exact (zero i j original).2
    · intro i d M ha
      have original (z : ℂ) := ha z
      rw [values i] at original
      exact (affine i d M original).2
  have reserve : FamilyAdmittedAt data.carrier L.family (data.familyReserve L.request) := by
    cases req
    rw [eq_of_heq tests]
    let early := fullRoomWeakenFamily A earlier A.commonBound le_rfl
    let cut := (data.plan L.request).working.refines_familyAdmission (data.familyReserve_nonnegative L.request)
    have earlyAngular : early.InAngularRooms :=
      ControlledPacketTests.InAngularRooms.of_refines earlier (fun _ => rfl) angular
    have earlyHeld : data.carrier.Carries early := CarriedFamily.weaken held earlier (fun _ => rfl)
    have sameTests (i : ι) : (early.weaken cut rfl).test i =
        (fullRoomWeakenFamily A paid.refines A.commonBound le_rfl).test i :=
      PacketTest.weaken_trans (A.test i) cut earlier
    refine ⟨?_, ?_, ⟨data.familyReserve_nonnegative L.request, ⟨⟨early, ⟨earlyAngular, earlyHeld⟩,
      fun i => (sameTests i).symm⟩⟩⟩⟩
    · exact ControlledPacketTests.InAngularRooms.of_refines paid.refines (fun _ => rfl) angular
    · exact CarriedFamily.weaken held paid.refines (fun _ => rfl)
  exact ⟨L, req, rooms.selected_angular _ _ _ reserve (fun i => (L.evaluation i).flag), Or.inr again, kept, zero, affine⟩

#print axioms reservedLiftsOnWeakenedEvaluation
#print axioms reservedSampleLifts_onExistingHistories
#print axioms ReservedExistingSampleHistories.accepted_lifts

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {Ctx : PacketData C}
  (data : PacketData Out) (V : RoomComplexPathSupply C Ctx)
  (nativeOutput : PacketRequest m n k b → PacketRequest m n k b)

/-- Readiness remembers both the output admission and the finite native
input selected before the family. -/
def PreparedComplexReady (R Q : PacketRequest m n k b) : Prop :=
  PaysFiniteRequest R Q ∧ Q.retainedJoins = R.retainedJoins ∧
  PaysFiniteRequest ((data.plan R).working.familyAdmission (data.familyReserve R) (data.familyReserve_nonnegative R)) Q ∧
  data.coherenceOrder ≤ Q.jetOrder ∧ V.ready (nativeOutput R) Q

/-- Choose a ready input before any family. The selected output admission,
identifying order, and earlier native request are paid together. -/
theorem preparedComplexReady_exists (joins : ∀ R, (nativeOutput R).retainedJoins = R.retainedJoins)
    (R : PacketRequest m n k b) : ∃ Q, PreparedComplexReady data V nativeOutput R Q := by
  let P := data.plan R
  let admitted := P.working.familyAdmission (data.familyReserve R) (data.familyReserve_nonnegative R)
  let base : PacketRequest m n k b := { admitted with jetOrder := max admitted.jetOrder data.coherenceOrder }
  have admitsFit : admitted.Refines base :=
    ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Set.Subset.rfl, le_max_left _ _, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  have fit : P.working.Refines admitted := P.working.refines_familyAdmission (data.familyReserve_nonnegative R)
  obtain ⟨q, ready⟩ := V.ready_exists (nativeOutput R)
  have qJoins := (V.ready_input_joins _ q ready).trans (joins R)
  have baseJoins : base.retainedJoins = R.retainedJoins := data.availability.initial_joins R
  let Q := appendFiniteDemand base [q]
  obtain ⟨basePays, members⟩ := appendFiniteDemand_pays base [q]
  have nativePays := members q (List.mem_singleton_self q)
  have kept : Q.retainedJoins = R.retainedJoins := by
    refine (appendFiniteDemand_retainedJoins [q] (fun W member => ?_)).trans baseJoins
    rw [List.mem_singleton.mp member, qJoins, baseJoins]
  have native := V.ready_enlarge (nativeOutput R) q Q ready nativePays.refines (kept.trans qJoins.symm)
    nativePays.buffers nativePays.safe nativePays.collar
  refine ⟨Q, ?_, kept, ?_, ?_, native⟩
  · exact (show PaysFiniteRequest R base from
      ⟨P.refines.trans (fit.trans admitsFit), P.buffer_requests, P.safe_interval, P.collar_window⟩).trans basePays
  · exact (show PaysFiniteRequest admitted base from ⟨admitsFit, fun _ h => h, le_rfl, le_rfl⟩).trans basePays
  · exact (le_max_right admitted.jetOrder data.coherenceOrder).trans basePays.refines.2.2.2.2.2.2.2.2.1

/-- Enlarging the ready input keeps every paid field and the actual native request. -/
theorem preparedComplexReady_enlarge {R Q L : PacketRequest m n k b}
    (ready : PreparedComplexReady data V nativeOutput R Q) (pays : PaysFiniteRequest Q L)
    (joins : L.retainedJoins = Q.retainedJoins) : PreparedComplexReady data V nativeOutput R L :=
  ⟨ready.1.trans pays, joins.trans ready.2.1, ready.2.2.1.trans pays,
    ready.2.2.2.1.trans pays.refines.2.2.2.2.2.2.2.2.1,
    V.ready_enlarge (nativeOutput R) Q L ready.2.2.2.2 pays.refines joins pays.buffers pays.safe pays.collar⟩

/-- The selected request pays the output's working controls and its reserve. -/
theorem preparedComplexReady_spec {R Q : PacketRequest m n k b}
    (ready : PreparedComplexReady data V nativeOutput R Q) :
    R.Refines (data.plan Q).working ∧ (data.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p, p ∈ R.angularBufferPowers → p ∈ (data.plan Q).working.angularBufferPowers) ∧
    (data.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (data.plan Q).working.collarWindowConstant ∧
    data.coherenceOrder ≤ (data.plan Q).working.jetOrder ∧ PlannedOutputControls data R Q ∧
    ((data.plan R).working.familyAdmission (data.familyReserve R) (data.familyReserve_nonnegative R)).Refines
      (data.plan Q).working := by
  obtain ⟨paid, joins, admission, order, _⟩ := ready
  let P := data.plan Q
  have backstep := admission.refines.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨paid.refines.trans P.refines, (data.availability.initial_joins Q).trans joins,
    fun p hp => P.buffer_requests p (paid.buffers p hp), P.safe_interval.trans paid.safe,
    paid.collar.trans P.collar_window, order.trans P.refines.2.2.2.2.2.2.2.2.1, ?_,
    admission.refines.trans P.refines⟩
  exact ⟨admission.refines.2.2.2.2.1, admission.refines.2.2.2.2.2.1, admission.buffers,
    admission.safe, admission.collar, admission.refines.2.2.2.2.2.2.2.2.1,
    admission.refines.2.2.2.2.2.2.2.2.2.1, (le_add_of_nonneg_right (data.familyReserve_nonnegative R)).trans backstep⟩

#print axioms preparedComplexReady_exists
#print axioms preparedComplexReady_enlarge
#print axioms preparedComplexReady_spec

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) (V : RoomComplexPathSupply C Ctx)

/-- The selected earlier reference is the room receipt on each literal family. -/
def reservedSampleRooms : SupplyRooms Out (S.datum regime prepare order coherence) :=
  SupplyRooms.ofAdmissions _ (fun _ _ _ admitted => admitted)

/-- An evaluation retains its admitted native input at a request paying the
finite controls and the Taylor order of its actual working cut. -/
def reservedOffers : DatumEvaluationRooms Out (S.datum regime prepare order coherence) where
  accepts Q _ A E := ∃ q, PaysFiniteRequest Q q ∧ q.retainedJoins = Q.retainedJoins ∧
    (Ctx.plan q).working.taylorOrder ≤ (S.plan Q).working.taylorOrder ∧
    Nonempty (NativeSampleAtAnchor V q A fun i => S.same.symm.flag (E i).flag)

variable {V}

/-- The output admission is paid before any family. The lift retains an
existing history or constructs its marked native lift at that admission.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:46–77,223–241,663–817`. -/
theorem reservedSampleLifts {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (level : order = Ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    {R Q : PacketRequest m n k b} (ready : PreparedComplexReady (S.datum regime prepare order coherence) V S.native R Q)
    {ι : Type} (A : ControlledPacketTests F b (S.plan Q).working ι)
    (E : ∀ i, PacketEvaluation Out (A.test i))
    (accepted : (reservedEvaluationRoomsWithExistingHistories (S.reservedOffers regime prepare coherence V)).accepts Q ι A E)
    (room : (S.reservedSampleRooms regime prepare coherence).familyRoom Q ι A)
    (atoms : List (PacketAtom Out)) (jets : order ≤ (S.plan R).working.jetOrder) (μ : VanishingModulus) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, SamplePoints (data := S.datum regime prepare order coherence) (Q := Q) R A E atoms μ H points →
        ReservedAcceptedLift (S.reservedSampleRooms regime prepare coherence)
          (reservedEvaluationRoomsWithExistingHistories (S.reservedOffers regime prepare coherence V)) R A E atoms points K := by
  let rooms := S.reservedSampleRooms regime prepare coherence
  let offers := S.reservedOffers regime prepare coherence V
  obtain ⟨_, joins, earlier, _, native⟩ := ready
  rcases accepted with ⟨q, pays, same, enough, ⟨offer⟩⟩ | existing
  · have nativeQ := V.ready_enlarge (S.native R) Q q native pays.refines same pays.buffers pays.safe pays.collar
    have admitted : FamilyAdmittedAt S.chart A (S.reserve Q) := rooms.family_of Q ι A room
    have held : Ctx.carrier.Carries A := S.chart_projects admitted.2.1
    exact S.liftOfReservedOffer regime prepare level coherence marked atMarks contextRooms main backgrounds
      rooms offers nativeQ enough A admitted.1 held E offer atoms jets μ
  · have use : PaysFiniteRequest (S.plan R).working (S.plan Q).working :=
      (show PaysFiniteRequest (S.plan R).working
        ((S.plan R).working.familyAdmission (S.reserve R) (S.reserve_nonnegative R)) from
        ⟨(S.plan R).working.refines_familyAdmission (S.reserve_nonnegative R), fun _ h => h, le_rfl, le_rfl⟩).trans
        (earlier.trans (plannedRequest_pays (S.plan Q)))
    have useEarlier := earlier.refines.trans (S.plan Q).refines
    have kept : (S.plan Q).working.retainedJoins = (S.plan R).working.retainedJoins :=
      (S.plan_joins Q).trans (joins.trans (S.plan_joins R).symm)
    obtain ⟨K, lift⟩ := existing.accepted_lifts (R := R) rooms offers
      use useEarlier kept (fun _ h => (List.not_mem_nil h).elim) jets atoms
    exact ⟨K, A.threshold, fun e used => ⟨e, used, rfl⟩,
      fun points atPoints => lift points atPoints.anchor atPoints.ready atPoints.inside⟩

#print axioms reservedSampleRooms
#print axioms reservedSampleLifts

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) (V : RoomComplexPathSupply C Ctx)

/-- On each selected ready request, the controlled reply retains the earlier
admission of its output and the accepted evaluation for later samples.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,95–127,663–673,780–786`. -/
def ReservedControlledRepliesAt
    (accepts : DatumEvaluationRooms Out (S.datum regime prepare order coherence)) : Prop :=
  ∀ R Q, PreparedComplexReady (S.datum regime prepare order coherence) V S.native R Q →
    ∀ (ι : Type) (A : ControlledPacketTests F b (S.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i)),
    A.Covers (S.plan Q).comparisons → FamilyAdmittedAt S.chart A (S.reserve Q) →
    OrdinaryTaylorControl A (S.plan Q).working.taylorOrder →
    ∃ O : FlagPacketResponse A seed,
      accepts.accepts Q ι O.family O.evaluation ∧
      FamilyAdmittedAt S.chart O.family (S.reserve Q) ∧
      Nonempty (OrdinaryTaylorControl O.family (S.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (S.plan Q) O ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧ O.KeepsJoins

/-- The selected native reply grows at every demand paid in its working request. -/
def ReservedNativeWorkingReplies : Prop :=
  ∀ R Q, PreparedComplexReady (S.datum regime prepare order coherence) V S.native R Q →
    ∀ (ι : Type) (A : ControlledPacketTests F b (S.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i)),
    A.Covers (S.plan Q).comparisons → FamilyAdmittedAt S.chart A (S.reserve Q) →
    OrdinaryTaylorControl A (S.plan Q).working.taylorOrder →
    ∃ O : FlagPacketResponse A seed,
      (S.reservedOffers regime prepare coherence V).accepts Q ι O.family O.evaluation ∧
      FamilyAdmittedAt S.chart O.family (S.reserve Q) ∧
      Nonempty (OrdinaryTaylorControl O.family (S.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (S.plan Q) O ∧
      (∀ L, L.Refines (S.plan Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧ O.KeepsJoins

/-- Replies to prepared controlled families with native or continued evaluations. -/
def ReservedControlledReplies : Prop :=
  S.ReservedControlledRepliesAt regime prepare coherence V
    (reservedEvaluationRoomsWithExistingHistories (S.reservedOffers regime prepare coherence V))

/-- The selected controlled response retains the actual native offer. -/
def ReservedNativeControlledReplies : Prop :=
  S.ReservedControlledRepliesAt regime prepare coherence V (S.reservedOffers regime prepare coherence V)

theorem ReservedNativeControlledReplies.to_reserved
    (responses : S.ReservedNativeControlledReplies regime prepare coherence V) :
    S.ReservedControlledReplies regime prepare coherence V := by
  intro R Q ready ι A seed covers admitted taylor
  obtain ⟨O, offer, rest⟩ := responses R Q ready ι A seed covers admitted taylor
  exact ⟨O, Or.inl offer, rest⟩

/-- The selected finite input and the actual sample lift provide the full
complex continuation once the controlled reply retains its earlier admission. -/
def complexPathsOfReservedControlledReplies {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (level : order = Ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (responses : S.ReservedControlledReplies regime prepare coherence V) :
    RoomComplexPathSupply Out (S.datum regime prepare order coherence) where
  rooms := S.reservedSampleRooms regime prepare coherence
  evaluations := reservedEvaluationRoomsWithExistingHistories (S.reservedOffers regime prepare coherence V)
  ready := PreparedComplexReady (S.datum regime prepare order coherence) V S.native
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
  controlled_response R Q ready ι A seed covers room taylor := by
    let rooms := S.reservedSampleRooms regime prepare coherence
    obtain ⟨O, accepted, admitted, rest⟩ := responses R Q ready ι A seed covers
      (rooms.family_of Q ι A room) taylor
    exact ⟨O, accepted, rooms.selected_angular Q ι O.family admitted (fun i => (O.evaluation i).flag), rest⟩
  lifts R Q ready ι A E accepted _ room _ atoms jets μ := by
    obtain ⟨K, H, names, lift⟩ := S.reservedSampleLifts regime prepare coherence level marked atMarks
      contextRooms main backgrounds ready A E accepted room atoms jets μ
    exact ⟨K, H, names, fun points anchor small far domain inside occurs nonreal incident ordinary =>
      lift points ⟨anchor, small, far, domain, inside, occurs, nonreal, incident, ordinary⟩⟩

#print axioms complexPathsOfReservedControlledReplies

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {Ctx : PacketData C} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 16000000 in
/-- The fixed room of the plan may be narrowed while admitting the same
earlier family and retaining the literal response. -/
theorem reservedLiteralReply_inOrdinaryRoom (P₀ : PlannedPacketRequest Out R)
    (O : OrdinaryRoom n b) (small : O.smaller ⊆ P₀.working.ordinary.smaller)
    (large : O.larger ⊆ P₀.working.ordinary.larger)
    (extra : ℝ) (positive : 0 ≤ extra)
    (shape : ∀ S T, S.SameGrowthShape T → growth S = growth T)
    (reply : ∀ (ι : Type)
      (B : ControlledPacketTests F b (replyReferenceRequest P₀.working extra positive) ι),
      B.InAngularRooms → Ctx.carrier.Carries B →
      let A := B.weaken (refines_replyReference P₀.working positive) rfl
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
        ∃ V : FlagPacketResponse A seed, V.family = A ∧ PlannedCuts P₀ V ∧ V.KeepsJoins ∧
          (∀ L, L.Refines P₀.working → PacketLabelGrowth V.family V.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets V H ∧ ResponseSourceLosses V) :
    let plan := planInOrdinaryRoom P₀ O small large
    ∀ (ι : Type) (B : ControlledPacketTests F b (replyReferenceRequest plan.working extra positive) ι),
      B.InAngularRooms → Ctx.carrier.Carries B →
      let A := B.weaken (refines_replyReference plan.working positive) rfl
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
        ∃ V : FlagPacketResponse A seed, V.family = A ∧ PlannedCuts plan V ∧ V.KeepsJoins ∧
          (∀ L, L.Refines plan.working → PacketLabelGrowth V.family V.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets V H ∧ ResponseSourceLosses V := by
  dsimp only
  intro ι B angular carried seed
  let plan := planInOrdinaryRoom P₀ O small large
  let A := B.weaken (refines_replyReference plan.working positive) rfl
  let range := PacketFamilyOrdinaryRange.of_box_subset B P₀.working.ordinary large
  let wide : ControlledPacketTests F b (replyReferenceRequest P₀.working extra positive) ι :=
    packetFamilyOnOrdinaryRoom B P₀.working.ordinary range
  let readWide := wide.weaken (refines_replyReference P₀.working positive) rfl
  let flags (i : ι) : PacketFlagEvaluation Out (readWide.test i) := { seed i with }
  have held : Ctx.carrier.Carries wide := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨answer, family, cuts, keeps, grows, H, far, targets, losses⟩ := reply ι wide angular held flags
  let fitRange : PacketFamilyOrdinaryRange readWide O := familyOwnRoomRange A
  let transported : FlagPacketResponse A seed := responseOnOrdinaryRoomWithJoins fitRange P₀.working.retainedJoins
    (fun _ h => h) answer
  have literal : transported.family = A := by
    change packetFamilyOnOrdinaryRoomWithJoins answer.family O P₀.working.retainedJoins (fitRange.on_response answer) = A
    have rebox (B' : ControlledPacketTests F b P₀.working ι) (same : B' = readWide)
        (room : PacketFamilyOrdinaryRange B' O) :
        packetFamilyOnOrdinaryRoomWithJoins B' O P₀.working.retainedJoins room = A := by
      subst B'
      rfl
    exact rebox _ family _
  refine ⟨transported, literal, cuts, ⟨fun i j => keeps.1 i j, fun i sign j u hf hA => keeps.2 i sign j u hf hA⟩, ?_, H, far,
    responseOnOrdinaryRoomWithJoins_forward fitRange P₀.working.retainedJoins (fun _ h => h) answer targets losses⟩
  intro L held
  let original := L.withRoom P₀.working.ordinary
  have supported : original.Refines P₀.working := held.onOrdinaryRoom P₀.working.ordinary
  have same : original.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
  have measured := PacketLabelGrowth.of_sameShape same.symm ((shape original L same) ▸ grows original supported)
  exact labelGrowthOnOrdinaryRoomWithJoins (fitRange.on_response answer) P₀.working.retainedJoins measured


#print axioms reservedLiteralReply_inOrdinaryRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft



namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- A longer earlier cut pays any shorter reserve at the same working request. -/
theorem replyReferenceRequest_mono (W : PacketRequest m n k b) {small large : ℝ}
    (nonnegative : 0 ≤ small) (enough : small ≤ large) :
    (replyReferenceRequest W small nonnegative).Refines (replyReferenceRequest W large (nonnegative.trans enough)) :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, Set.Subset.rfl, le_rfl, le_rfl,
    by change W.backstep + small ≤ W.backstep + large; linarith,
    Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

/-- An earlier reference can pay a finite reserve floor while keeping the
same selected working answer, its canonical cuts and its literal response.
Source: `04-calculus.tex:36–58,768–790,795–817`. -/
def PreparedScalarAnswers.withReserveFloor {chart : FamilyCarrier C}
    (P : PreparedScalarAnswers chart Out growth) : PreparedScalarAnswers chart Out growth where
  Answer := P.Answer × ℝ
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  later := by
    intro a R since
    obtain ⟨next, pays, extension, joins, fits⟩ := P.later a.1 R since
    exact ⟨⟨next, a.2⟩, pays, extension, joins, fits⟩
  reserve a := max (P.reserve a.1) a.2
  reserve_nonnegative a := (P.reserve_nonnegative a.1).trans (le_max_left _ _)
  reply := by
    intro a ι B rooms carried
    let fit := replyReferenceRequest_mono (P.working a.1) (P.reserve_nonnegative a.1)
      (le_max_left (P.reserve a.1) a.2)
    have answer := P.reply a.1 ι (B.weaken fit rfl)
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) rooms)
      (CarriedFamily.weaken carried fit (fun _ => rfl))
    dsimp only at answer ⊢
    rw [family_weaken_trans B (refines_replyReference (P.working a.1) (P.reserve_nonnegative a.1)) fit rfl rfl] at answer
    exact answer

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

/-- The selected common answer pays the actual finite controls of the
context plan while keeping the original finite request. -/
theorem commonPreparedAnswer_overPlan (S : PreparedListAnswers V L G) (R : PacketRequest m n k b) :
    ∃ a : CommonPreparedAnswer S R,
      (Ctx.plan R).working.Refines (a.working.withItems (Ctx.plan R).working) := by
  obtain ⟨selected⟩ := commonPreparedAnswer_nonempty S ((Ctx.plan R).working.withItems R)
  have fit : R.Refines ((Ctx.plan R).working.withItems R) := by
    obtain ⟨_, joins, _, _, side, angle, _, _, jet, taylor, backstep, small, large, _⟩ := (Ctx.plan R).refines
    exact ⟨Subset.rfl, joins, Subset.rfl, fun _ h => h, side, angle, fun _ h => h, Subset.rfl,
      jet, taylor, backstep, small, large, fun _ h => h⟩
  have pays : PaysFiniteRequest R ((Ctx.plan R).working.withItems R) :=
    ⟨fit, (Ctx.plan R).buffer_requests, (Ctx.plan R).safe_interval, (Ctx.plan R).collar_window⟩
  refine ⟨⟨selected.answer, selected.working, selected.on, selected.common,
    pays.trans selected.paid, selected.joins.trans (Ctx.availability.initial_joins R)⟩, ?_⟩
  obtain ⟨_, joins, _, _, side, epsilon, _, _, jet, taylor, backstep, small, large, _⟩ := selected.paid.refines
  exact ⟨Subset.rfl, joins, Subset.rfl, fun _ h => h, side, epsilon, fun _ h => h, Subset.rfl,
    jet, taylor, backstep, small, large, fun _ h => h⟩

variable (S : PreparedListAnswers V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)
  (carried : CarriedHistories Ctx Ctx.availability) (select : ∀ R, CommonPreparedAnswer S R)

/-- The common member plan uses the same answer and additionally pays the
chosen earlier range of the context. The floor is retained by room fits. -/
def preparedMemberSetupWithReserveFloor (extra : PacketRequest m n k b → ℝ) (e : Fin v) :
    PreparedAnsweredSetup Ctx ((S.scalar shape carrier e).withReserveFloor) where
  same := sameFrame_of_atom (L e)
  carried := carried
  shape := shape e
  rooms := by
    rintro ⟨⟨⟨a, O⟩, on, small, large⟩, floor⟩ O' smaller larger
    exact ⟨⟨⟨⟨a, O'⟩, on, smaller.trans small, larger.trans large⟩, floor⟩, rfl, rfl⟩
  first R := ⟨(select R).scalar S shape carrier e, extra R⟩
  paid R := ((select R).working_scalar S shape carrier e).symm ▸ (select R).paid
  joins R := by
    change ((S.scalar shape carrier e).working ((select R).scalar S shape carrier e)).retainedJoins = R.retainedJoins
    rw [(select R).working_scalar S shape carrier e]
    exact (select R).joins

/-- A nonnegative context reserve is paid in addition to the selected
scalar's reserve before the common plan reads any working family. -/
theorem preparedMemberSetupWithReserveFloor_covers (contextReserve : PacketRequest m n k b → ℝ)
    (nonnegative : ∀ R, 0 ≤ contextReserve R) (e : Fin v) (R : PacketRequest m n k b) :
    let a := select R
    let floor := fun R => S.reserve (select R).answer + contextReserve R
    let member := preparedMemberSetupWithReserveFloor S shape carrier carried select floor e
    member.reserve R = S.reserve a.answer + contextReserve R := by
  intros
  change max (S.reserve (select R).answer) (S.reserve (select R).answer + contextReserve R) = _
  exact max_eq_right (by linarith [nonnegative R])

/-- The selected common answer pays the actual context controls. Fitting
its ordinary room preserves that finite fit. -/
theorem preparedMemberSetupWithReserveFloor_contextFits
    (selectFits : ∀ R, (Ctx.plan R).working.Refines ((select R).working.withItems (Ctx.plan R).working))
    (extra : PacketRequest m n k b → ℝ) (e : Fin v) (R : PacketRequest m n k b) :
    let member := preparedMemberSetupWithReserveFloor S shape carrier carried select extra e
    (Ctx.plan R).working.Refines ((member.plan R).working.withItems (Ctx.plan R).working) := by
  intro member
  have working : (member.answerPlan R).working = (select R).working :=
    (select R).working_scalar S shape carrier e
  have fit : (member.answerPlan R).working.Refines (member.plan R).working :=
    (planOnReservedNativeAnchorRoom_controls (member.answerPlan R) Ctx (member.reserve R) (member.reserve_nonnegative R)).1
  have combined : ((member.answerPlan R).working.withItems (Ctx.plan R).working).Refines
      ((member.plan R).working.withItems (Ctx.plan R).working) := by
    obtain ⟨_, joins, _, _, side, epsilon, _, _, jet, taylor, backstep, small, large, _⟩ := fit
    exact ⟨Subset.rfl, joins, Subset.rfl, fun _ h => h, side, epsilon, fun _ h => h, Subset.rfl,
      jet, taylor, backstep, small, large, fun _ h => h⟩
  rw [working] at combined
  exact (selectFits R).trans combined

#print axioms preparedMemberSetupWithReserveFloor_contextFits

#print axioms commonPreparedAnswer_overPlan
#print axioms preparedMemberSetupWithReserveFloor
#print axioms preparedMemberSetupWithReserveFloor_covers

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

/-- The selected scalar's reply on the datum's fitted room returns that
literal family at the same planned cuts and growth constants. -/
theorem literalReplies (R : PacketRequest m n k b) (ι : Type)
    (B : ControlledPacketTests F b (replyReferenceRequest (S.plan R).working (S.reserve R) (S.reserve_nonnegative R)) ι)
    (angular : B.InAngularRooms) (held : Ctx.carrier.Carries B) :
    let A := B.weaken (refines_replyReference (S.plan R).working (S.reserve_nonnegative R)) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ V : FlagPacketResponse A seed, V.family = A ∧ PlannedCuts (S.plan R) V ∧ V.KeepsJoins ∧
          (∀ L, L.Refines (S.plan R).working → PacketLabelGrowth V.family V.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets V H ∧ ResponseSourceLosses V := by
  have fit := (planOnReservedNativeAnchorRoom_controls (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)).1
  refine reservedLiteralReply_inOrdinaryRoom (S.answerPlan R) (S.plan R).working.ordinary
    fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1
    (S.reserve R) (S.reserve_nonnegative R) S.shape ?_ ι B angular held
  intro indices earlier rooms carried
  dsimp only
  intro seed
  obtain ⟨O, same, cuts, grows, far, common, targets, losses⟩ := P.reply (S.first R) indices earlier rooms carried seed
  exact ⟨O, same, cuts, O.keepsJoins_of_family_eq same, grows, far, common, targets, losses⟩

/-- A native sample offer reads the same retained marks after identifying
its literal test family. -/
def _root_.Hilbert16.CleanRoom.JointGrowth.NativeSampleAtAnchor.onFamily
    {V : RoomComplexPathSupply C Ctx} {q W : PacketRequest m n k b} {ι : Type}
    {A B : ControlledPacketTests F b W ι} {flags : ∀ i, PacketFlagEvaluation C (A.test i)}
    (offer : NativeSampleAtAnchor V q A flags) (same : A = B)
    (flags' : ∀ i, PacketFlagEvaluation C (B.test i))
    (marks : ∀ i sign j, (flags' i).lift sign j = (flags i).lift sign j) : NativeSampleAtAnchor V q B flags' := by
  cases same
  exact offer.onSameMarks (fun i => funext fun sign => funext fun j => marks i sign j)

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) {V : RoomComplexPathSupply C Ctx}

/-- On the selected literal family, the scalar evaluation is the controlled
reply with the same earlier chart receipt. Its native evaluation reads the
same seed marks and serves the later samples. -/
theorem controlledReply_onLiteralNativeOffer_withWorkingGrowth {Q q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (S.plan Q).working ι} {seed : ∀ i, PacketFlagEvaluation Out (A.test i)}
    (B : ControlledPacketTests F b (replyReferenceRequest (S.plan Q).working (S.reserve Q) (S.reserve_nonnegative Q)) ι)
    (angular : B.InAngularRooms) (held : S.chart.Carries B)
    (pays : PaysFiniteRequest Q q) (joins : q.retainedJoins = Q.retainedJoins)
    (enough : (Ctx.plan q).working.taylorOrder ≤ (S.plan Q).working.taylorOrder) :
    let read := B.weaken (refines_replyReference (S.plan Q).working (S.reserve_nonnegative Q)) rfl
    ∀ {H : RateThreshold m} (flags : ∀ i, PacketFlagEvaluation Out (read.test i)),
    FlagSourceStartAdvance seed flags H →
    NativeSampleAtAnchor V q read (fun i => S.same.symm.flag (flags i)) →
    (∀ i, (A.test i).workingAnchor ≤ (read.test i).workingAnchor) →
    (∀ i, (read.test i).ordinary = (A.test i).ordinary) →
    ∃ O : FlagPacketResponse A seed,
      (S.reservedOffers regime prepare coherence V).accepts Q ι O.family O.evaluation ∧
      FamilyAdmittedAt S.chart O.family (S.reserve Q) ∧
      Nonempty (OrdinaryTaylorControl O.family (S.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (S.plan Q) O ∧
      (∀ L, L.Refines (S.plan Q).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧ O.KeepsJoins := by
  intro read H flags advance offer later ordinary
  let fit := refines_replyReference (S.plan Q).working (S.reserve_nonnegative Q)
  have taylor := ordinaryTaylorControl_of_weaken (B := read) fit (fun _ => rfl) held.taylor
  have active : FamilyAdmittedAt S.chart read (S.reserve Q) :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
      CarriedFamily.weaken held fit (fun _ => rfl),
      PreparedBefore.ofLiteral (S.reserve_nonnegative Q) B ⟨angular, held⟩ fit⟩
  obtain ⟨response, exactFamily, cuts, keeps, grows, _, _, _, _⟩ :=
    S.literalReplies Q ι B angular (S.chart_projects held) flags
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

theorem controlledReply_onLiteralNativeOffer {Q q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (S.plan Q).working ι} {seed : ∀ i, PacketFlagEvaluation Out (A.test i)}
    (B : ControlledPacketTests F b (replyReferenceRequest (S.plan Q).working (S.reserve Q) (S.reserve_nonnegative Q)) ι)
    (angular : B.InAngularRooms) (held : S.chart.Carries B)
    (pays : PaysFiniteRequest Q q) (joins : q.retainedJoins = Q.retainedJoins)
    (enough : (Ctx.plan q).working.taylorOrder ≤ (S.plan Q).working.taylorOrder) :
    let read := B.weaken (refines_replyReference (S.plan Q).working (S.reserve_nonnegative Q)) rfl
    ∀ {H : RateThreshold m} (flags : ∀ i, PacketFlagEvaluation Out (read.test i)),
    FlagSourceStartAdvance seed flags H →
    NativeSampleAtAnchor V q read (fun i => S.same.symm.flag (flags i)) →
    (∀ i, (A.test i).workingAnchor ≤ (read.test i).workingAnchor) →
    (∀ i, (read.test i).ordinary = (A.test i).ordinary) →
    ∃ O : FlagPacketResponse A seed,
      (S.reservedOffers regime prepare coherence V).accepts Q ι O.family O.evaluation ∧
      FamilyAdmittedAt S.chart O.family (S.reserve Q) ∧
      Nonempty (OrdinaryTaylorControl O.family (S.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (S.plan Q) O ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧ O.KeepsJoins := by
  intro read H flags advance offer later ordinary
  obtain ⟨O, accepted, admitted, taylor, keepsOrdinary, anchor, cuts, grows, joins⟩ :=
    S.controlledReply_onLiteralNativeOffer_withWorkingGrowth regime prepare coherence B angular held
      pays joins enough flags advance offer later ordinary
  exact ⟨O, accepted, admitted, taylor, keepsOrdinary, anchor, cuts,
    fun L ext => grows L (ext.refines.trans (S.plan Q).refines), joins⟩

#print axioms controlledReply_onLiteralNativeOffer_withWorkingGrowth
#print axioms literalReplies
#print axioms controlledReply_onLiteralNativeOffer

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) {V : RoomComplexPathSupply C Ctx}

/-- The selected controlled reply first retunes the native input on its
admission. After reading that native evaluation it narrows the earlier
reference, then uses the scalar's exact literal reply and planned cuts.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,95–127,663–673,695–817`. -/
theorem reservedNativeWorkingReplies_of_context (forward : FullForwardData Ctx)
    (contextFits : ∀ Q, (Ctx.plan Q).working.Refines ((S.plan Q).working.withItems (Ctx.plan Q).working))
    (reserveCovered : ∀ Q, Ctx.familyReserve Q ≤ S.reserve Q) :
    S.ReservedNativeWorkingReplies regime prepare coherence V := by
  intro R Q ready ι A seed _ admitted _
  let W := (S.plan Q).working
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
  have held : S.chart.Carries earlier :=
    ⟨reference.admitted.2.tuned, reference.admitted.2.side_power, reference.admitted.2.references, reference.admitted.2.taylor⟩
  have earlierRates : CommonFar earlier earlier.threshold := rateGapInput_rates A rates regular
  have shorter : (Ctx.plan Q).working.backstep ≤ W.backstep := (contextFits Q).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨X⟩ := admittedNativeReply_on_reserved_sample_cut V ready.2.2.2.2 shorter (contextFits Q)
    (S.reserve Q) (S.reserve_nonnegative Q) earlier reference.admitted.1 (S.chart_projects held)
    forward (reserveCovered Q) earlierRates (fun i => S.same.symm.flag (flags i))
  obtain ⟨B', angular, carried, responseFlags, advance, ordinary, later, starts, names, sample⟩ :=
    X.earlierReadingAtSamples shorter reference.admitted.1 held flags
  have marks (i : ι) (sign : Bool) (j : Fin m) :
      (S.same.symm.flag (responseFlags i)).lift sign j = (S.same.symm.flag (flags i)).lift sign j := advance.lifts i sign j
  let offer := X.sampleAtAnchor_onEarlierReading shorter advance.toSourceFamilyStartAdvance
    marks ordinary starts names sample
  obtain ⟨O, accepted, continued, taylor, retainsOrdinary, anchor, cuts, grows, keeps⟩ :=
    S.controlledReply_onLiteralNativeOffer_withWorkingGrowth regime prepare coherence B' angular carried
      ⟨Q.refines_refl, fun _ h => h, le_rfl, le_rfl⟩ rfl (contextFits Q).2.2.2.2.2.2.2.2.2.1
      responseFlags advance offer later ordinary
  let transferred := O.onInputTests sameTest rfl seed
  let restored := restoreResponse (rates := rates) (growth := regular) transferred
  have restoredOffer :
      (S.reservedOffers regime prepare coherence V).accepts Q ι restored.family restored.evaluation := by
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

theorem ReservedNativeWorkingReplies.to_native
    (responses : S.ReservedNativeWorkingReplies regime prepare coherence V) :
    S.ReservedNativeControlledReplies regime prepare coherence V := by
  intro R Q ready ι A seed covers admitted taylor
  obtain ⟨O, accepted, rooms, retainedTaylor, ordinary, anchor, cuts, grows, joins⟩ :=
    responses R Q ready ι A seed covers admitted taylor
  exact ⟨O, accepted, rooms, retainedTaylor, ordinary, anchor, cuts,
    fun L ext => grows L (ext.refines.trans (S.plan Q).refines), joins⟩

theorem reservedNativeControlledReplies_of_context (forward : FullForwardData Ctx)
    (contextFits : ∀ Q, (Ctx.plan Q).working.Refines ((S.plan Q).working.withItems (Ctx.plan Q).working))
    (reserveCovered : ∀ Q, Ctx.familyReserve Q ≤ S.reserve Q) :
    S.ReservedNativeControlledReplies regime prepare coherence V :=
  ReservedNativeWorkingReplies.to_native S regime prepare coherence
    (S.reservedNativeWorkingReplies_of_context regime prepare coherence forward contextFits reserveCovered)

#print axioms reservedNativeWorkingReplies_of_context

/-- The original controlled continuation accepts the native offers produced by the selected response. -/
theorem reservedControlledReplies_of_context (forward : FullForwardData Ctx)
    (contextFits : ∀ Q, (Ctx.plan Q).working.Refines ((S.plan Q).working.withItems (Ctx.plan Q).working))
    (reserveCovered : ∀ Q, Ctx.familyReserve Q ≤ S.reserve Q) :
    S.ReservedControlledReplies regime prepare coherence V :=
  ReservedNativeControlledReplies.to_reserved S regime prepare coherence V
    (S.reservedNativeControlledReplies_of_context regime prepare coherence forward contextFits reserveCovered)

#print axioms reservedNativeControlledReplies_of_context
#print axioms reservedControlledReplies_of_context

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

variable (S : PreparedListAnswers V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)
  (carried : CarriedHistories Ctx Ctx.availability)

/-- The selected common answer includes the finite native controls before
any family is admitted. -/
noncomputable def commonPreparedAnswerAtContext (R : PacketRequest m n k b) : CommonPreparedAnswer S R :=
  (commonPreparedAnswer_overPlan (Ctx := Ctx) S R).choose

/-- Paying an earlier reserve changes the native admission request, and
the fitted working request is still common to every listed member. -/
theorem preparedMemberSetupWithReserveFloor_working
    (select : ∀ R, CommonPreparedAnswer S R) (extra : PacketRequest m n k b → ℝ) (e : Fin v) (R : PacketRequest m n k b) :
    let a := select R
    let reserve := max (S.reserve a.answer) (extra R)
    let nonnegative := (S.reserve_nonnegative a.answer).trans (le_max_left _ _)
    let native := nativeAnchorDemand (replyReferenceRequest a.working reserve nonnegative)
    let setup := preparedMemberSetupWithReserveFloor S shape carrier carried select extra e
    (setup.plan R).working = a.working.withRoom (Ctx.plan native).working.ordinary := by
  intro a reserve nonnegative native setup
  have working : (setup.answerPlan R).working = a.working := (select R).working_scalar S shape carrier e
  change (setup.answerPlan R).working.withRoom (Ctx.plan (setup.native R)).working.ordinary = _
  have demand : setup.native R = native := by
    dsimp [PreparedAnsweredSetup.native, reservedNativeAnchorDemand, native]
    rw [working]
    rfl
  rw [working, demand]

/-- The selected working plan supplies its own complex continuation. The
context uses its recorded marked continuation and the selected scalar reads
its reply on the literal family of the earlier reference. -/
theorem preparedMemberDatumPlans_from_native
    (e₀ : Fin v) (retained : RetainedContinuation Ctx V.mark)
    (forward : FullForwardData Ctx) (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors)
    (atMarks : ∀ e, ReadsAtMarks Ctx.carrier V.mark (L e).core)
    (main : ∀ e, TerminalMarksFree (L e).core.toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((L e).core.backgroundAtlas l)) :
    let select := commonPreparedAnswerAtContext (Ctx := Ctx) S
    let extra := fun R => S.reserve (select R).answer + Ctx.familyReserve R
    let setup := preparedMemberSetupWithReserveFloor S shape carrier carried select extra
    (∀ e, PacketCoherence (L e).core Ctx.coherenceOrder (setup e).plan) → PreparedMemberDatumPlans S e₀ := by
  classical
  intro select extra setup coherence
  let prepare e := (setup e).preparedRebases rebases
  have regimes (e : Fin v) : Nonempty (PacketRegimeWitness (L e).core) :=
    (setup e).same.regime_exists Ctx.regime
  let regime (e : Fin v) := Classical.choice (regimes e)
  let D (e : Fin v) := (setup e).datum (regime e) (prepare e) Ctx.coherenceOrder (coherence e)
  have fits (e : Fin v) (Q : PacketRequest m n k b) :
      (Ctx.plan Q).working.Refines (((setup e).plan Q).working.withItems (Ctx.plan Q).working) :=
    preparedMemberSetupWithReserveFloor_contextFits S shape carrier carried select
      (fun R => (commonPreparedAnswer_overPlan (Ctx := Ctx) S R).choose_spec) extra e Q
  obtain ⟨nativeSupply, marked⟩ := retained.continued
  have paths (e : Fin v) : Nonempty (RoomComplexPathSupply (L e).core (D e)) := by
    have reserveCovered (Q : PacketRequest m n k b) : Ctx.familyReserve Q ≤ (setup e).reserve Q := by
      have equal := preparedMemberSetupWithReserveFloor_covers S shape carrier carried select Ctx.familyReserve
        Ctx.familyReserve_nonnegative e Q
      change (setup e).reserve Q = S.reserve (select Q).answer + Ctx.familyReserve Q at equal
      rw [equal]
      linarith [S.reserve_nonnegative (select Q).answer]
    have responses := (setup e).reservedControlledReplies_of_context (regime e) (prepare e) (coherence e)
      (V := nativeSupply) forward (fits e) reserveCovered
    exact ⟨(setup e).complexPathsOfReservedControlledReplies (regime e) (prepare e) (coherence e)
      nativeSupply rfl marked (atMarks e) retained.angular (main e) (backgrounds e) responses⟩
  refine ⟨D, fun e => (setup e).receipts (regime e) (prepare e) Ctx.coherenceOrder (coherence e) (paths e),
    fun _ => rfl, ?_, ?_⟩
  · intro Q ι B held
    exact carrier ▸ (setup e₀).chart_projects held
  · intro R
    let chosen := select R
    let reserve := max (S.reserve chosen.answer) (extra R)
    let nonnegative : 0 ≤ reserve := (S.reserve_nonnegative chosen.answer).trans (le_max_left _ _)
    let native := nativeAnchorDemand (replyReferenceRequest chosen.working reserve nonnegative)
    let room := (Ctx.plan native).working.ordinary
    have fitsRoom : chosen.working.Refines (Ctx.plan native).working :=
      ((refines_replyReference chosen.working nonnegative).trans (nativeAnchorDemand_refines _)).trans (Ctx.plan native).refines
    exact ⟨⟨chosen.answer, chosen.working, room, chosen.on, chosen.common,
      fitsRoom.2.2.2.2.2.2.2.2.2.2.2.1, fitsRoom.2.2.2.2.2.2.2.2.2.2.2.2.1, chosen.paid,
      fun e => preparedMemberSetupWithReserveFloor_working S shape carrier carried select extra e R⟩⟩

#print axioms commonPreparedAnswerAtContext
#print axioms preparedMemberSetupWithReserveFloor_working
#print axioms preparedMemberDatumPlans_from_native

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
