import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredSamples
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleInput
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawRealAxisTests
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRetainedContinuation
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSupplyWithExistingHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Lifts of an answered scalar from an admitted evaluation of the context

The lift of the context at the chosen samples carries the answer of the output request. The lift is evaluated at the
marks of its free paths, and the listed atoms of the new scalar keep their domains and germs at the samples.
Source: `03-separation.tex:78–112,142–172,187–205,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

namespace AnsweredSetup

variable {Ctx : PacketData C} {P : ScalarAnswers Ctx.carrier Out growth} (S : AnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (level : order = Ctx.coherenceOrder) (coherence : PacketCoherence Out order S.plan)

private theorem state_read {W : PacketRequest m n k b} {T : PacketTest F n b W} {G : PacketEvaluation Out T}
    {marks : Bool → Fin m → Tag} (eq : G.lift = marks) {H : PacketPathState Out} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation Out (A.test i)}
    {bounds : DifferentiatedPacketBounds A E} {i : ι} (state : H = memberState A E bounds i) (test : A.test i = T)
    (value : HEq (E i) G) :
    H.request = W ∧ HEq (H.family.test ()) T ∧ (H.evaluation ()).lift = marks := by
  subst state
  subst test
  obtain rfl := eq_of_heq value
  exact ⟨rfl, HEq.rfl, eq⟩

include level in
set_option maxHeartbeats 3000000 in
/-- An admitted evaluation of the context on the same inputs lifts the evaluated family of the new scalar at the
chosen samples. Source: `03-separation.tex:78–112,142–172,187–205,1211–1287`;
`04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/
theorem lifts_of_offer {V : RoomComplexPathSupply C Ctx} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (offers : DatumEvaluationRooms Out (S.datum regime prepare order coherence))
    {R Q q : PacketRequest m n k b} (ready : V.ready (nativeAnchorDemand (S.answerPlan R).working) q)
    (enough : (Ctx.plan q).working.taylorOrder ≤ (S.plan Q).working.taylorOrder) {ι : Type}
    (A : ControlledPacketTests F b ((S.datum regime prepare order coherence).plan Q).working ι)
    (inRoomsA : A.InAngularRooms) (heldA : Ctx.carrier.Carries A)
    (E : ∀ i, PacketEvaluation Out (A.test i)) (offer : NativeSampleInput V q A fun i => S.same.symm.flag (E i).flag)
    (atoms : List (PacketAtom Out)) (enoughJets : order ≤ (S.plan R).working.jetOrder)
    (μ : VanishingModulus) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, SamplePoints R A E atoms μ H points →
        AcceptedLift (S.sampleRooms regime prepare order coherence)
          (evaluationRoomsWithExistingHistories offers) R A E atoms points K := by
  let N := nativeAnchorDemand (S.answerPlan R).working
  let W := (S.plan R).working
  let M := (Ctx.plan N).working
  obtain ⟨_, fitM, sameRoom, _, joinsW⟩ := planOnNativeAnchorRoom_controls (S.answerPlan R) Ctx
  have joinsM : M.retainedJoins = W.retainedJoins := (Ctx.availability.initial_joins N).trans joinsW.symm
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
  have fit : W.Refines (Ctx.plan L₀.request).working := by
    rw [req]
    exact fitM
  -- the answer on the lifted family
  let B₀ : ControlledPacketTests F b W ι := fullRoomWeakenFamily L₀.family fit K.constant L₀.common_bound
  let B : ControlledPacketTests F b W ι := testsOnRealAxis B₀
  obtain ⟨angularL, heldL⟩ := contextRooms _ _ _ (V.rooms.family_of _ _ _ room)
  have angular₀ : B₀.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angularL
  have angular : B.InAngularRooms := testsOnRealAxis_angular angular₀
  have held : Ctx.carrier.Carries B := testsOnRealAxis_carried (CarriedFamily.weaken heldL fit fun _ => rfl)
  let flags₀ (i : ι) : PacketFlagEvaluation Out (B₀.test i) := S.same.flag (weakenFlag (L₀.evaluation i).flag fit)
  let flags (i : ι) : PacketFlagEvaluation Out (B.test i) := { flags₀ i with }
  obtain ⟨G, bounds, lifts, grows⟩ := P.onFamily (S.plan_answered R) B angular held flags
  have contextLift (i : ι) : (G i).lift = (L₀.evaluation i).lift := lifts i
  let E' (i : ι) : PacketEvaluation Out (B.test i) := evaluationAtSample main backgrounds (G i) (E i)
  -- the points in the lifted rooms
  have past (i : ι) : (L₀.family.test i).workingAnchor - W.backstep < (points i).re :=
    (sub_lt_self _ W.backstep_positive).trans_le (L₀.anchor i)
  have inRooms (i : ι) (sign : Bool) (j : Fin m) (here : points i ∈ ((A.test i).geometry.room sign j).domain) :
      points i ∈ ((B.test i).geometry.room sign j).domain :=
    (L₀.family.test i).mem_weaken_domain fit (before.bands i sign j (offer.inside i sign j here)) (past i)
  have domains (i : ι) : points i ∈ (B.test i).ordinary.domain ∧ points i ∈ (B.test i).path.domain := by
    obtain ⟨sign, j, here⟩ := at_points.incident i
    have moved := inRooms i sign j here
    exact ⟨((B.test i).room_ordinary_range moved).1, (B.test i).geometry.path_domain sign j moved⟩
  have nativeInput (i : ι) : (offer.native.test i).input (points i) = (A.test i).input (points i) := by
    unfold PacketTest.input
    rw [offer.free i, offer.ordinary i]
  have input (i : ι) : (B.test i).input (points i) = (A.test i).input (points i) :=
    (L₀.input i).trans (nativeInput i)
  have bandGerms (i : ι) (a : PacketAtom Out) (ha : a ∈ atoms) (sign : Bool) (j : Fin m) (uses : UsesBand a sign j) :
      SameGermAt a.function ((E i).lift sign j) ((G i).lift sign j) ((A.test i).input (points i)) := by
    have free : (G i).lift = mark (A.test i).path.freeLog := (contextLift i).trans ((marks i).trans (by rw [offer.free i]))
    rw [free]
    exact (atFree i sign j (points i) (band i a ha uses) fun d hd => at_points.ready i d (List.mem_append_right _ hd)).atom
      a uses
  have reads (i : ι) (a : PacketAtom Out) (ha : a ∈ atoms) := evaluationAtSample_reads main backgrounds (G i) (E i) a
    (bandGerms i a ha) (input i).symm (domains i).1 (domains i).2 (inRooms i) (at_points.inside i a ha)
  -- the histories on the lifted context
  have histories (i : ι) : ∃ h : AnsweredHistory L₀.supply P, h.state = memberState B G bounds i := by
    have request : (L₀.supply.state (L₀.history i)).request = (Ctx.plan L₀.request).working := L₀.history_request i
    refine answeredMember (S.plan_answered R) bounds grows i (L₀.history i) ?_ ?_ ?_
    · rw [request]
      exact ControlFit.of_refines fit
    · rw [request, req]
      exact joinsM
    · refine polynomialStateOnContext_of_heq request (L₀.history_test i) (L₀.history_lifts i) ?_
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, le_rfl, (L₀.family.test i).commonStart_le_weakenCut fit, contextLift i,
        fun _ => rfl, fun _ _ _ _ => rfl⟩
  choose h state using histories
  let supply : PacketPathSupply Out (S.datum regime prepare order coherence) := S.liftedSupply L₀.supply carriedL
  let history (i : ι) : supply.History := Sum.inr ⟨(h i).state, ⟨h i, rfl⟩⟩
  have stored (i : ι) := state_read (T := B.test i) (G := G i) rfl (state i) rfl HEq.rfl
  have supplyGrowth : AvailabilityLabelGrowth supply growth := S.liftedSupply_growth L₀.supply carriedL
  have foot (i : ι) : (((points i).re : ℝ) : ℂ) ∈ (L₀.family.test i).ordinary.domain := by
    have late : (L₀.family.test i).geometry.commonStart < (points i).re := by
      rw [(L₀.family.test i).geometry_backstep]
      exact (sub_lt_self _ (Ctx.plan L₀.request).working.backstep_positive).trans_le (L₀.anchor i)
    exact L₀.family.ordinary_forward_strip i _ (by simpa using late)
      (by rw [(L₀.family.test i).geometry_backstep] at late; simpa using late.le)
      (by simpa using (L₀.family.test i).ordinary.halfWidth_positive)
  let L : ComplexPacketLiftFamily A E atoms points K' := {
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
  have accepted : ExistingSampleHistories (data := S.datum regime prepare order coherence) R B E' :=
    ⟨angular, (S.chart_carries R B).mpr held, fun i _ value => ordinaryOnRealAxis_zero (L₀.family.test i).ordinary value,
      fun i _ _ value => ordinaryOnRealAxis_affine (L₀.family.test i).ordinary value,
      supply, history, supplyGrowth, stored⟩
  exact ⟨L, rfl, ⟨angular, B, rfl, (S.chart_carries R B).mpr held⟩, Or.inr accepted, ⟨supplyGrowth, inRooms⟩, zeros, constraints⟩

#print axioms lifts_of_offer

end AnsweredSetup

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}
  {Ctx : PacketData C} {V : RoomComplexPathSupply C Ctx}
  {W q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The reading of an actual marked lift at the selected scalar answer.
The native request pays the admission before the literal working cut is taken. -/
def MarkedScalarReading (P : PreparedScalarAnswers Ctx.carrier Out growth) (a : P.Answer)
    (offer : NativeSampleInput V q A seed) (points : ι → ℂ) (K : ComplexPathLiftControl)
    (L : ComplexPacketLiftFamily offer.native offer.evaluation [] points K)
    (req : L.request = nativeAnchorDemand (P.admission a)) : Prop :=
  let fit : (P.admission a).Refines (Ctx.plan L.request).working :=
    req.symm ▸ ((nativeAnchorDemand_refines (P.admission a)).trans
      (Ctx.plan (nativeAnchorDemand (P.admission a))).refines)
  let B := testsOnRealAxis (fullRoomWeakenFamily L.family fit K.constant L.common_bound)
  let T := P.reading a B
  ∃ (E : ∀ i, PacketEvaluation Out (T.test i)) (_ : DifferentiatedPacketBounds T E),
    (∀ i, (E i).lift = (L.evaluation i).lift) ∧
    (∀ i, (T.test i).input (points i) = (A.test i).input (points i)) ∧
    (∀ i, (T.test i).workingAnchor ≤ (points i).re) ∧
    (∀ i, (T.test i).workingAnchor - (P.working a).backstep < (points i).re) ∧
    ∀ Q, Q.Refines (P.working a) → PacketLabelGrowth T E Q (growth Q)

/-- Choose the native lift at the admission of the selected answer. The
ordinary room premise belongs to that native request and the same samples. -/
theorem PreparedScalarAnswers.marked_lifts (P : PreparedScalarAnswers Ctx.carrier Out growth) (a : P.Answer)
    (same : SameFrame C Out) (offer : NativeSampleInput V q A seed)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (ready : V.ready (nativeAnchorDemand (P.admission a)) q)
    (enough : (Ctx.plan q).working.taylorOrder ≤ W.taylorOrder)
    (coherence : Ctx.coherenceOrder ≤ (Ctx.plan (nativeAnchorDemand (P.admission a))).working.jetOrder)
    (roomControls : ∀ R (B : ControlledPacketTests F b (Ctx.plan R).working ι),
      V.rooms.familyRoom R ι B → B.InAngularRooms ∧ Ctx.carrier.Carries B)
    (μ : VanishingModulus) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i j d, 0 < d → d ≤ W.taylorOrder →
          ‖realJet d (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤
            μ.value (points i).re) →
        (∀ i, H.Ready (A.test i).path (points i).re) → (∀ i, (points i).im ≠ 0) →
        (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
        (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
          (Ctx.plan (nativeAnchorDemand (P.admission a))).working.ordinary.smaller) →
        ∃ (L : ComplexPacketLiftFamily offer.native offer.evaluation [] points K)
          (req : L.request = nativeAnchorDemand (P.admission a)),
          (∀ i, (L.evaluation i).lift = mark (offer.native.test i).path.freeLog) ∧
            MarkedScalarReading P a offer points K L req := by
  obtain ⟨K, H, names, lift⟩ := offer.marked_lifts marked ready enough [] coherence μ
  refine ⟨K, H, names, fun points anchors jets rates nonreal incident ordinary => ?_⟩
  obtain ⟨L, req, room, _, _, _, marks, _, _⟩ := lift points anchors jets rates
    (fun _ _ h => (List.not_mem_nil h).elim) (fun _ _ h => (List.not_mem_nil h).elim)
    nonreal incident ordinary
  refine ⟨L, req, marks, ?_⟩
  unfold MarkedScalarReading
  let fit : (P.admission a).Refines (Ctx.plan L.request).working :=
    req.symm ▸ ((nativeAnchorDemand_refines (P.admission a)).trans
      (Ctx.plan (nativeAnchorDemand (P.admission a))).refines)
  let B₀ := fullRoomWeakenFamily L.family fit K.constant L.common_bound
  let B := testsOnRealAxis B₀
  let T := P.reading a B
  obtain ⟨angular, carried⟩ := roomControls L.request L.family room
  have angularB : B.InAngularRooms := testsOnRealAxis_angular
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
  have carriedB : Ctx.carrier.Carries B := testsOnRealAxis_carried
    (CarriedFamily.weaken carried fit (fun _ => rfl))
  let flags₀ (i : ι) : PacketFlagEvaluation Out (B₀.test i) := same.flag (weakenFlag (L.evaluation i).flag fit)
  let flags (i : ι) : PacketFlagEvaluation Out (B.test i) := { flags₀ i with }
  let readingSeeds (i : ι) : PacketFlagEvaluation Out (T.test i) :=
    weakenFlag (flags i) (refines_replyReference (P.working a) (P.reserve_nonnegative a))
  obtain ⟨G, bounds, lifts, grows⟩ := P.onFamily a B angularB carriedB readingSeeds
  refine ⟨G, bounds, lifts, ?_, L.anchor, fun i => (sub_lt_self _ (P.working a).backstep_positive).trans_le (L.anchor i), grows⟩
  intro i
  have original : (offer.native.test i).input (points i) = (A.test i).input (points i) := by
    unfold PacketTest.input
    rw [offer.free i, offer.ordinary i]
  exact (L.input i).trans original

#print axioms PreparedScalarAnswers.marked_lifts

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
