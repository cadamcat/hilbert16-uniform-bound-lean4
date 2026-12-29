import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawRetainOrdinary
import Hilbert16.CleanRoom.Tools.JointLawCertifiedReplyFamily
import Hilbert16.CleanRoom.Tools.JointLawFittedReplyReadback
import Hilbert16.CleanRoom.Tools.JointLawWorkingReplyOnOrdinaryRoom
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Tools.JointLawAnsweredRebase
/-! # Member data with a prescribed earlier admission -/

set_option maxHeartbeats 4000000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R : PacketRequest m n k b}

abbrev reservedNativeAnchorDemand (plan : PlannedPacketRequest Out R) (reserve : ℝ)
    (nonnegative : 0 ≤ reserve) : PacketRequest m n k b :=
  nativeAnchorDemand (replyReferenceRequest plan.working reserve nonnegative)

/-- Fit the planned reading to the ordinary room of the actual native
admission plan. The native plan is chosen after the answer reserve. -/
def planOnReservedNativeAnchorRoom (plan : PlannedPacketRequest Out R) (Ctx : PacketData C)
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) : PlannedPacketRequest Out R :=
  let Q := reservedNativeAnchorDemand plan reserve nonnegative
  let native := (Ctx.plan Q).working
  let fit := ((refines_replyReference plan.working nonnegative).trans (nativeAnchorDemand_refines _)).trans (Ctx.plan Q).refines
  { plan with
    working := plan.working.withRoom native.ordinary
    refines := plan.refines.trans (refines_requestWithRoom plan.working.refines_refl plan.working.ordinary native.ordinary
      fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1) }

theorem planOnReservedNativeAnchorRoom_controls (plan : PlannedPacketRequest Out R) (Ctx : PacketData C)
    (reserve : ℝ) (nonnegative : 0 ≤ reserve) :
    let Q := reservedNativeAnchorDemand plan reserve nonnegative
    let native := (Ctx.plan Q).working
    let output := (planOnReservedNativeAnchorRoom plan Ctx reserve nonnegative).working
    let admission := replyReferenceRequest output reserve nonnegative
    plan.working.Refines output ∧ admission.Refines native ∧
      admission.backstep + 2 ≤ native.backstep := by
  dsimp only
  let Q := reservedNativeAnchorDemand plan reserve nonnegative
  let A := replyReferenceRequest plan.working reserve nonnegative
  let native := (Ctx.plan Q).working
  have fit : A.Refines native := (nativeAnchorDemand_refines A).trans (Ctx.plan Q).refines
  have ordinary : plan.working.ordinary = A.ordinary := rfl
  refine ⟨refines_requestWithRoom plan.working.refines_refl plan.working.ordinary native.ordinary
    (ordinary ▸ fit.2.2.2.2.2.2.2.2.2.2.2.1) (ordinary ▸ fit.2.2.2.2.2.2.2.2.2.2.2.2.1),
    refines_requestWithRoom fit native.ordinary native.ordinary Subset.rfl Subset.rfl, ?_⟩
  exact (Ctx.plan Q).refines.2.2.2.2.2.2.2.2.2.2.1

section ProfiledAnchors

variable (Ctx : PacketData C) (carried : CarriedHistories Ctx Ctx.availability)
  (plan : ∀ R, PlannedPacketRequest Out R) (growth : PacketRequest m n k b → ℝ)
  (reserve : PacketRequest m n k b → ℝ) (nonnegative : ∀ R, 0 ≤ reserve R)

local notation "fitted" => fun R => planOnReservedNativeAnchorRoom (plan R) Ctx (reserve R) (nonnegative R)

include carried

/-- Produce the profiled initial histories by admitting their raised
native sides and evaluating the literal reading. -/
theorem profiledReservedHistoriesOnNativeRoom_with_sidePower
    (reply : CarriedReservedWorkingReplies Ctx.carrier fitted reserve nonnegative growth)
    (R : PacketRequest m n k b)
    (T : PacketTargets Out ((fitted) R).working)
    (contextTargets : PacketTargets C ((fitted) R).working)
    (point : T.point = contextTargets.point)
    (band : T.firstBand = contextTargets.firstBand)
    (lifts : T.lift = contextTargets.lift)
    (flags : ∀ {S : PacketTest F n b ((fitted) R).working}, PacketFlagEvaluation C S → PacketFlagEvaluation Out S)
    (sameLift : ∀ {S : PacketTest F n b ((fitted) R).working} (E : PacketFlagEvaluation C S), (flags E).lift = E.lift)
    (rates : ∀ e ∈ ((fitted) R).comparisons, RateGapExpression e)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : AnalyticProfiledHistories Ctx (fitted) growth R T M, ∀ q,
      (Ctx.availability.state (I.history q).native).request =
        (Ctx.plan (reservedNativeAnchorDemand (plan R) (reserve R) (nonnegative R))).working ∧
      ((I.history q).state.family.test ()).geometry.sidePower ≤
        ((Ctx.availability.state (I.history q).native).family.test ()).geometry.sidePower := by
  let nativeRequest := reservedNativeAnchorDemand (plan R) (reserve R) (nonnegative R)
  let W := ((fitted) R).working
  let admission := replyReferenceRequest W (reserve R) (nonnegative R)
  let native : PacketTargets C (Ctx.plan nativeRequest).working := {
    contextTargets with ordinary_range := contextTargets.ordinary_range }
  let earlierTargets : PacketTargets C admission := {
    contextTargets with ordinary_range := contextTargets.ordinary_range }
  have nativeAffine : ∀ q, OrdinaryConstraint b M (fun j => (native.point q (Fin.castAdd k j) : ℂ)) := by
    change ∀ q, OrdinaryConstraint b M (fun j => (contextTargets.point q (Fin.castAdd k j) : ℂ))
    rw [← point]
    exact affine
  obtain ⟨I, ⟨profile⟩, ordinary, _, ⟨geometry⟩, forward, rate, _, history, read⟩ :=
    Ctx.uniform_forward_anchors.subspace_produce d M nativeRequest native nativeAffine
  obtain ⟨_, fit, width⟩ := planOnReservedNativeAnchorRoom_controls (plan R) Ctx (reserve R) (nonnegative R)
  have present : (Finset.univ : Finset (Fin m)).Nonempty := ⟨C.firstBand, Finset.mem_univ _⟩
  let eps := Finset.univ.inf' present geometry.epsilon
  have epsPositive : 0 < eps := (Finset.lt_inf'_iff present).mpr fun j _ => geometry.epsilon_positive j
  have epsSmall j : eps ≤ geometry.epsilon j := Finset.inf'_le geometry.epsilon (Finset.mem_univ j)
  obtain ⟨i₀, earlier, _, angular, powers, ⟨prof⟩, ⟨geom⟩, uniform, rateEarlier, ordinaryEarlier, contour⟩ :=
    nativeAnchorsOnRaisedCommonSides (targets' := earlierTargets) I fit width rfl rfl rfl profile geometry forward
      epsPositive epsSmall rate M ordinary
  have held : Ctx.carrier.Carries earlier.family := carried.carries_family history (fun q => (read q).1)
    (fun q => (read q).2.1) (fun q => q + i₀) (fun q => (contour q).1) (fun q => (contour q).2.2.1)
    (fun q => (powers q).le) (profiledAnchor_ordinaryTaylor earlier prof)
  let cut := refines_replyReference W (nonnegative R)
  let Jctx := earlier.ofEvaluation (T := contextTargets) cut rfl rfl rfl rfl
    (fun q => (earlier.evaluation q).weaken cut) (fun _ _ => rfl) (earlier.coverage_weaken cut)
  obtain ⟨⟨profileRead⟩, ⟨geometryRead⟩, forwardRead, rateRead, ordinaryRead⟩ :=
    nativeAnchorsOnWeakerRequest_profile (targets' := contextTargets) earlier cut rfl rfl rfl
      prof geom uniform rateEarlier M ordinaryEarlier
  have profileCtx : OrdinaryAnchorProfileData Jctx := { profileRead with }
  have geometryCtx : UniformAnchorGeometry Jctx := { geometryRead with }
  have forwardCtx : Jctx.family.UniformForwardThresholds := forwardRead
  let seed := fun q => flags (Jctx.evaluation q).flag
  obtain ⟨O, _, keepsO, grows, H, far, ready, _⟩ := reply R ℕ earlier.family angular held seed
  have seedMarks (q : ℕ) : (seed q).lift = (Jctx.evaluation q).lift := sameLift (Jctx.evaluation q).flag
  have seedLifts (q : ℕ) (sign : Bool) : (seed q).lift sign T.firstBand = T.lift (Jctx.subsequence q) := by
    rw [seedMarks q, band, lifts]
    exact Jctx.anchor_lift q sign
  obtain ⟨i₁, J, bounds, _, path, _, marks, ⟨profileJ⟩, ordinaryJ, ⟨geometryJ⟩, forwardJ, rateJ, selectedFamily, growsJ⟩ :=
    profiledAnchorsFromReadyReply_with_family (target := T) (outputNames := ((fitted) R).comparisons) (flags := seed)
      Jctx point profileCtx geometryCtx forwardCtx rates O seedLifts seedMarks keepsO far ready rateRead M
      ordinaryRead growth grows
  have start (q : ℕ) : (J.family.test q).geometry.commonStart = (Jctx.family.test (q + i₁)).geometry.commonStart := by
    rw [(J.family.test q).geometry_backstep, (path q).2, (Jctx.family.test (q + i₁)).geometry_backstep]
  let linked (q : ℕ) : AnalyticNativeHistory (K := Out) Ctx growth := {
    state := polynomialAnchorState J bounds q
    native := history (q + i₁ + i₀)
    origin := by
      have measured : PolynomialStateOnContext (polynomialAnchorState J bounds q) (Jctx.family.test (q + i₁))
          (Jctx.evaluation (q + i₁)).lift :=
        ⟨(path q).1, (path q).2.ge, (start q).ge, marks.lifts q, marks.angles q,
          fun sign j u past => marks.good q sign j u past (start q ▸ past)⟩
      obtain ⟨same, anchor, origin, mark, angles, good⟩ := contour (q + i₁)
      have laterCut : (earlier.family.test (q + i₁)).geometry.commonStart ≤
          (Jctx.family.test (q + i₁)).geometry.commonStart :=
        (earlier.family.test (q + i₁)).commonStart_le_weakenCut cut
      have onNative := measured.of_context_readback same anchor.ge (origin.trans laterCut) mark
        (congrFun angles) (fun sign j u past => good sign j u (laterCut.trans_lt past))
      have nativeRead := read (q + i₁ + i₀)
      exact polynomialStateOnContext_of_heq nativeRead.1 nativeRead.2.1 nativeRead.2.2.1 onNative
    growth := fun L paid => (growsJ L paid).2 q }
  refine ⟨⟨J, bounds, profileJ, geometryJ, forwardJ, rateJ, ordinaryJ, fun L paid => (growsJ L paid).1,
    linked, fun _ => rfl⟩, fun q => ⟨(read (q + i₁ + i₀)).1, ?_⟩⟩
  have nativePower (p : ℕ) :
      (I.family.test p).geometry.sidePower =
        ((Ctx.availability.state (history p)).family.test ()).geometry.sidePower :=
    state_read (read p).1 (read p).2.1 (fun _ T => (I.family.test p).geometry.sidePower = T.geometry.sidePower) rfl
  change (J.family.test q).geometry.sidePower ≤
    ((Ctx.availability.state (history (q + i₁ + i₀))).family.test ()).geometry.sidePower
  have selectedPower : (J.family.test q).geometry.sidePower = (O.family.test (q + i₁)).geometry.sidePower :=
    congrArg (fun A : ControlledPacketTests F b W ℕ => (A.test q).geometry.sidePower) selectedFamily
  have replyPower : (O.family.test (q + i₁)).geometry.sidePower = (earlier.family.test (q + i₁)).geometry.sidePower :=
    O.side_power (q + i₁)
  exact (selectedPower.trans (replyPower.trans ((powers (q + i₁)).trans (nativePower (q + i₁ + i₀))))).le

end ProfiledAnchors

variable {Ctx : PacketData C} {growth : PacketRequest m n k b → ℝ}
  {P : PreparedScalarAnswers Ctx.carrier Out growth}

set_option maxHeartbeats 16000000 in
/-- The fixed room of the plan may be narrowed while admitting the same
earlier family and retaining the literal response. -/
theorem reservedWorkingReply_inOrdinaryRoom (P₀ : PlannedPacketRequest Out R)
    (O : OrdinaryRoom n b) (small : O.smaller ⊆ P₀.working.ordinary.smaller)
    (large : O.larger ⊆ P₀.working.ordinary.larger)
    (extra : ℝ) (positive : 0 ≤ extra)
    (shape : ∀ S T, S.SameGrowthShape T → growth S = growth T)
    (reply : ∀ (ι : Type)
      (B : ControlledPacketTests F b (replyReferenceRequest P₀.working extra positive) ι),
      B.InAngularRooms → Ctx.carrier.Carries B →
      let A := B.weaken (refines_replyReference P₀.working positive) rfl
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
        ∃ V : FlagPacketResponse A seed, PlannedCuts P₀ V ∧ V.KeepsJoins ∧
          (∀ L, L.Refines P₀.working → PacketLabelGrowth V.family V.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets V H ∧ ResponseSourceLosses V) :
    let plan := planInOrdinaryRoom P₀ O small large
    ∀ (ι : Type) (B : ControlledPacketTests F b (replyReferenceRequest plan.working extra positive) ι),
      B.InAngularRooms → Ctx.carrier.Carries B →
      let A := B.weaken (refines_replyReference plan.working positive) rfl
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
        ∃ V : FlagPacketResponse A seed, PlannedCuts plan V ∧ V.KeepsJoins ∧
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
  obtain ⟨answer, cuts, keeps, grows, H, far, targets, losses⟩ := reply ι wide angular held flags
  let fitRange : PacketFamilyOrdinaryRange readWide O := familyOwnRoomRange A
  let transported : FlagPacketResponse A seed := responseOnOrdinaryRoomWithJoins fitRange P₀.working.retainedJoins
    (fun _ h => h) answer
  refine ⟨transported, cuts, ⟨fun i j => keeps.1 i j, fun i sign j u hf hA => keeps.2 i sign j u hf hA⟩, ?_, H, far,
    responseOnOrdinaryRoomWithJoins_forward fitRange P₀.working.retainedJoins (fun _ h => h) answer targets losses⟩
  intro L held
  let original := L.withRoom P₀.working.ordinary
  have supported : original.Refines P₀.working := held.onOrdinaryRoom P₀.working.ordinary
  have same : original.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
  have measured := PacketLabelGrowth.of_sameShape same.symm ((shape original L same) ▸ grows original supported)
  exact labelGrowthOnOrdinaryRoomWithJoins (fitRange.on_response answer) P₀.working.retainedJoins measured

/-- Select the scalar answer before its native room and admission. -/
structure PreparedAnsweredSetup (Ctx : PacketData C) (P : PreparedScalarAnswers Ctx.carrier Out growth) where
  same : SameFrame C Out
  carried : CarriedHistories Ctx Ctx.availability
  shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q
  rooms : ∀ a (O : OrdinaryRoom n b), O.smaller ⊆ (P.working a).ordinary.smaller →
    O.larger ⊆ (P.working a).ordinary.larger →
    ∃ a', P.working a' = (P.working a).withRoom O ∧ P.reserve a' = P.reserve a
  first : PacketRequest m n k b → P.Answer
  paid : ∀ R, PaysFiniteRequest R (P.working (first R))
  joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins

namespace PreparedAnsweredSetup

variable (S : PreparedAnsweredSetup Ctx P)

def answerPlan (R : PacketRequest m n k b) : PlannedPacketRequest Out R := (P.cuts (S.first R)).plan (S.paid R)

abbrev reserve (R : PacketRequest m n k b) : ℝ := P.reserve (S.first R)

theorem reserve_nonnegative (R : PacketRequest m n k b) : 0 ≤ S.reserve R := P.reserve_nonnegative (S.first R)

def plan (R : PacketRequest m n k b) : PlannedPacketRequest Out R :=
  planOnReservedNativeAnchorRoom (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)

abbrev native (R : PacketRequest m n k b) : PacketRequest m n k b :=
  reservedNativeAnchorDemand (S.answerPlan R) (S.reserve R) (S.reserve_nonnegative R)

theorem plan_joins (R : PacketRequest m n k b) : (S.plan R).working.retainedJoins = R.retainedJoins := S.joins R

theorem plan_rates (R : PacketRequest m n k b) : PlanRateGap (S.plan R).toQuantitativePacketPlan :=
  fun _ here => (List.not_mem_nil here).elim

theorem plan_working (R : PacketRequest m n k b) : ∃ a : P.Answer,
    P.working a = (S.plan R).working ∧ P.reserve a = S.reserve R := by
  have fit := (planOnReservedNativeAnchorRoom_controls (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)).1
  exact S.rooms (S.first R) (S.plan R).working.ordinary fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem answerReplies : CarriedReservedWorkingReplies Ctx.carrier S.answerPlan S.reserve S.reserve_nonnegative growth :=
  P.answerReplies S.first S.paid

theorem replies : CarriedReservedWorkingReplies Ctx.carrier S.plan S.reserve S.reserve_nonnegative growth := by
  intro R
  have fit := (planOnReservedNativeAnchorRoom_controls (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)).1
  exact reservedWorkingReply_inOrdinaryRoom (S.answerPlan R) (S.plan R).working.ordinary
    fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1
    (S.reserve R) (S.reserve_nonnegative R) S.shape (S.answerReplies R)

theorem stored (a : P.Answer) (h : AnalyticNativeHistory (K := Out) Ctx growth)
    (request : h.state.request = P.working a)
    (fit : ControlFit (P.working a) (Ctx.availability.state h.native).request)
    (joins : (Ctx.availability.state h.native).request.retainedJoins = (P.working a).retainedJoins) :
    ∃ H : PreparedAnsweredHistory Ctx.availability P, H.state = h.state ∧ H.native = h.native := by
  obtain ⟨⟨R, family, E, bounds⟩, native, origin, measured⟩ := h
  change R = P.working a at request
  subst R
  exact ⟨⟨a, family, E, bounds, native, fit, joins, origin, measured⟩, rfl, rfl⟩

/-- The selected initial histories retain the native side-power bound and ordinary room. -/
theorem anchors_with_nativeBounds (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I : AnalyticProfiledHistories Ctx S.plan growth R T M)
      (history : ℕ → PreparedAnsweredHistory Ctx.availability P),
      (∀ q, (history q).state = polynomialAnchorState I.anchors I.bounds q) ∧
        ∀ q, (history q).native = (I.history q).native ∧
          (((history q).state.family.test ()).geometry.sidePower ≤
            ((Ctx.availability.state (history q).native).family.test ()).geometry.sidePower) ∧
          ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (history q).state.request.ordinary.larger →
            t ∈ C.ordinaryDomain := by
  have inside (q : ℕ) : T.point q ∈ C.realDomain :=
    S.same.symm.inside (T.point_admissible q) (Ctx.ordinary_room (S.native R) _
      ((S.plan R).working.ordinary.closure_inside (subset_closure (T.ordinary_range q))))
  let contextTargets := S.same.symm.targets T id strictMono_id inside Set.Subset.rfl
  obtain ⟨I, native⟩ := profiledReservedHistoriesOnNativeRoom_with_sidePower Ctx S.carried S.answerPlan growth S.reserve
    S.reserve_nonnegative S.replies R T contextTargets rfl rfl rfl (fun E => S.same.flag E) (fun _ => rfl)
    (S.plan_rates R) d M affine
  obtain ⟨a, atPlan, _⟩ := S.plan_working R
  have controls := (planOnReservedNativeAnchorRoom_controls (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)).2.1
  let fit := (refines_replyReference (S.plan R).working (S.reserve_nonnegative R)).trans controls
  have store (q : ℕ) : ∃ h : PreparedAnsweredHistory Ctx.availability P,
      h.state = (I.history q).state ∧ h.native = (I.history q).native := by
    refine stored a (I.history q) ((congrArg PacketPathState.request (I.exact_state q)).trans atPlan.symm) ?_ ?_
    · rw [atPlan, (native q).1]
      exact ControlFit.of_refines fit
    · rw [atPlan, (native q).1]
      exact Ctx.availability.initial_joins _
  choose history states linked using store
  refine ⟨I, history, fun q => (states q).trans (I.exact_state q), fun q => ⟨linked q, ?_, ?_⟩⟩
  · rw [states q, linked q]
    exact (native q).2
  · intro t here
    rw [congrArg PacketPathState.request ((states q).trans (I.exact_state q))] at here
    exact Ctx.ordinary_room (S.native R) t here

theorem anchors (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I : AnalyticProfiledHistories Ctx S.plan growth R T M)
      (history : ℕ → PreparedAnsweredHistory Ctx.availability P),
      (∀ q, (history q).state = polynomialAnchorState I.anchors I.bounds q) ∧
        ∀ q, (history q).native = (I.history q).native := by
  obtain ⟨I, history, states, native⟩ := S.anchors_with_nativeBounds R T d M affine
  exact ⟨I, history, states, fun q => (native q).1⟩

def states : PolynomialHistoryStates S.plan growth where
  History := PreparedAnsweredHistory Ctx.availability P
  state := PreparedAnsweredHistory.state
  planned_joins := S.plan_joins
  next h R later _ := by
    obtain ⟨reached, base, collars, window⟩ := h.continues S.same S.carried R later
    exact ⟨reached, base, fun sign j held adjacent z present _ => collars sign j held adjacent present, window⟩
  through R T := by
    obtain ⟨I, history, exact, _⟩ := S.anchors R T 0 Fin.elim0 fun _ j => Fin.elim0 j
    exact ⟨I.anchors, I.bounds, history, exact⟩
  state_growth h := h.measured

end PreparedAnsweredSetup

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

/-- A common initial answer fixes the working request and its reserve for
all member datums before their room is fitted to the context. -/
structure CommonPreparedAnswer (S : PreparedListAnswers V L G) (R : PacketRequest m n k b) where
  answer : S.Answer
  working : PacketRequest m n k b
  on : S.On answer univ
  common : ∀ e, (S.working answer).member e = working
  paid : PaysFiniteRequest R working
  joins : working.retainedJoins = R.retainedJoins

variable (S : PreparedListAnswers V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.InversePackets.DatumEstimates Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Hilbert16.CleanRoom.RateFamilyPreparation
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {Ctx : PacketData C}
  {plan : ∀ Q, PlannedPacketRequest Out Q} {V : PacketAvailability Out plan}
  (carried : CarriedHistories Ctx Ctx.availability) (growth : PacketRequest m n k b → ℝ)

include carried

/-- A cofinal native family is fitted to the earlier request before its
literal response is read. The output keeps the same selected indices. -/
theorem selectedAnalyticFamilyFromReservedReply_with_nativeSidePower
    (P : PlannedPacketRequest Out R) (extra : ℝ) (positive : 0 ≤ extra)
    (admissionFit : (replyReferenceRequest P.working extra positive).Refines W)
    (spare : (replyReferenceRequest P.working extra positive).backstep + 2 ≤ W.backstep)
    (reply : ∀ (B : ControlledPacketTests F b (replyReferenceRequest P.working extra positive) ℕ),
      B.InAngularRooms → Ctx.carrier.Carries B →
      let A := B.weaken (refines_replyReference P.working positive) rfl
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ O : FlagPacketResponse A seed, PlannedCuts P O ∧ O.KeepsJoins ∧
        (∀ L, L.Refines P.working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
        ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O)
    (flag : ∀ {T : PacketTest F n b P.working}, PacketFlagEvaluation C T → PacketFlagEvaluation Out T)
    (flagLift : ∀ {T : PacketTest F n b P.working} (E : PacketFlagEvaluation C T), (flag E).lift = E.lift)
    (base : V.History → Ctx.availability.History)
    (S : SelectedHistoryFamily Ctx.availability Ctx.uniform_forward_anchors.rateConstant W)
    (store : ∀ h : AnalyticNativeHistory (K := Out) Ctx growth, h.state.request = P.working →
      (Ctx.availability.state h.native).request = W →
      (h.state.family.test ()).geometry.sidePower ≤
        ((Ctx.availability.state h.native).family.test ()).geometry.sidePower →
      ∃ stored : V.History,
        V.state stored = h.state ∧ base stored = h.native)
    (certified : Ctx.uniform_forward_anchors.certified W S)
    (ordinary : RateGapOrdinaryGrowth S.family) (taylor : OrdinaryTaylorControl S.family P.working.taylorOrder) :
    ∃ (offset : ℕ) (J : SelectedHistoryFamily V Ctx.uniform_forward_anchors.rateConstant P.working),
      Ctx.uniform_forward_anchors.CofinalTransportCertificate base J growth ∧ J.GrowthAt R growth ∧
      ∀ q, (S.family.test (q + offset)).SameInputs (J.family.test q) ∧
        (J.family.test q).workingAnchor = (S.family.test (q + offset)).workingAnchor ∧
        (S.family.test (q + offset)).geometry.commonStart ≤ (J.family.test q).geometry.commonStart ∧
        (J.evaluation q).lift = (S.evaluation (q + offset)).lift ∧
        (J.family.test q).ordinary.domain = (S.family.test (q + offset)).ordinary.domain ∧
        ∀ sign j, ((J.family.test q).geometry.room sign j).domain ⊆
          ((S.family.test (q + offset)).geometry.room sign j).domain := by
  let cut := refines_replyReference P.working positive
  have fit : P.working.Refines W := cut.trans admissionFit
  obtain ⟨N, B, initialSeed, angularB, taylorB, _, powers, threshold, initialRead⟩ :=
    selectedFamily_onRaisedSideRooms S admissionFit spare ordinary taylor
  let A := B.weaken cut rfl
  let E (q : ℕ) : PacketFlagEvaluation C (A.test q) := weakenFlag (initialSeed q) cut
  let flags (q : ℕ) := flag (E q)
  have seedMarks (q : ℕ) : (flags q).lift = (E q).lift := flagLift (E q)
  have held : Ctx.carrier.Carries B := carried.carries_family S.history S.request S.tests (fun q => q + N)
    (fun q => (initialRead q).1) (fun q => (initialRead q).2.2.1) (fun q => (powers q).le) taylorB
  have angular : A.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines cut (fun _ => rfl) angularB
  have names : A.threshold = S.family.threshold := threshold
  obtain ⟨taylorA⟩ : Nonempty (OrdinaryTaylorControl A P.working.taylorOrder) :=
    ordinaryTaylorControl_of_weaken cut (fun _ => rfl) taylorB
  have read (q : ℕ) : (S.family.test (q + N)).SameInputs (A.test q) ∧
      (A.test q).workingAnchor = (S.family.test (q + N)).workingAnchor ∧
      (S.family.test (q + N)).geometry.commonStart ≤ (A.test q).geometry.commonStart ∧
      (E q).lift = (S.evaluation (q + N)).lift ∧
      (A.test q).geometry.epsilon = (S.family.test (q + N)).geometry.epsilon ∧
      (A.test q).ordinary.domain = (S.family.test (q + N)).ordinary.domain ∧
      (∀ sign j, ((A.test q).geometry.room sign j).domain ⊆ ((S.family.test (q + N)).geometry.room sign j).domain) ∧
      ∀ sign j u, (A.test q).geometry.commonStart < u →
        ((A.test q).geometry.room sign j).good u = ((S.family.test (q + N)).geometry.room sign j).good u := by
    obtain ⟨same, anchor, start, marks, angles, domain, nested, good⟩ := initialRead q
    have later := (B.test q).commonStart_le_weakenCut cut
    exact ⟨same, anchor, start.trans later, marks, angles, domain,
      fun sign j _ hz => nested sign j ((B.test q).weaken_domain_subset cut hz),
      fun sign j u past => good sign j u (later.trans_lt past)⟩
  obtain ⟨O, _, keepsO, grows, H, numerical, targets, _⟩ := reply B angularB held flags
  obtain ⟨answer, ordinaryReply, _, _, _, _, growthReply, targetsReply, _, keepsAnswer⟩ :=
    flagResponse_retains_ordinary O taylorA
  have measuredGrowth (L : PacketRequest m n k b) (paid : L.Refines P.working) :=
    growthReply L _ (grows L paid)
  have transport (q : ℕ) :
      (flags q).lift = ((Ctx.availability.state (S.history (q + N))).evaluation ()).lift :=
    (seedMarks q).trans ((read q).2.2.2.1.trans (S.lifts (q + N)).symm)
  obtain ⟨history, projected, selectedStates⟩ := analyticHistories_onNativeReply
    (S.family.reindex (fun q => q + N)) (fun q => S.history (q + N))
    (fun q => S.request (q + N)) (fun q => S.tests (q + N)) fit.2.2.2.2.2.2.2.2.2.2.1 A flags
    (fun q => (read q).1) (fun q => (read q).2.1.ge) transport
    (fun q => (read q).2.2.2.2.1) (fun q => (read q).2.2.2.2.2.2.2) answer (keepsAnswer keepsO) measuredGrowth
  have nativeSide (q : ℕ) :
      ((history q).state.family.test ()).geometry.sidePower ≤
        ((Ctx.availability.state (history q).native).family.test ()).geometry.sidePower := by
    have readPower : (S.family.test (q + N)).geometry.sidePower =
        ((Ctx.availability.state (S.history (q + N))).family.test ()).geometry.sidePower :=
      state_read (S.request (q + N)) (S.tests (q + N))
        (fun _ T => (S.family.test (q + N)).geometry.sidePower = T.geometry.sidePower) rfl
    rw [selectedStates q, projected q]
    exact ((answer.side_power q).trans ((powers q).trans readPower)).le
  have forward : A.UniformClockFreeThresholds :=
    S.forward.onCofinalInputs (tendsto_add_atTop_nat N) (fun q => (read q).1) (fun q => (read q).2.1)
      fit.2.2.2.2.2.2.2.2.2.2.1 (fun e held => ⟨e, names ▸ held, rfl⟩)
  have clock : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor :=
    fun e held => S.clock_split e (names ▸ held)
  have anchors : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop :=
    (S.anchors_far.comp (tendsto_add_atTop_nat N)).congr (fun q => (read q).2.1.symm)
  have rates (q : ℕ) (j : Fin m) (u : ℝ) (past : (A.test q).geometry.commonStart < u) :
      (A.test q).path.referenceLog j u ≤ Ctx.uniform_forward_anchors.rateConstant * (A.test q).path.rate j u := by
    unfold FreePath.rate
    rw [← (read q).1.2.1]
    exact S.rate (q + N) j u ((read q).2.2.1.trans_lt past)
  obtain ⟨parameters, _, geometry⟩ := angular
  obtain ⟨M, aligned, _⟩ := (targetsReply H targets).retains_clock_free_anchor_tail answer numerical forward
  let index (q : ℕ) := q + M
  let tail := FlagPacketResponse.selectRows answer index
  have before (q : ℕ) : (tail.family.test q).workingAnchor = (S.family.test (q + M + N)).workingAnchor :=
    (aligned (q + M) (Nat.le_add_left _ _)).trans (read (q + M)).2.1
  choose stored states projection using fun q : ℕ => store (history (index q))
    (congrArg PacketPathState.request (selectedStates (index q)))
    ((congrArg (fun h => (Ctx.availability.state h).request) (projected (index q))).trans (S.request (index q + N)))
    (nativeSide (index q))
  have sourceHistory (q : ℕ) : base (stored q) = S.history (q + M + N) :=
    (projection q).trans (projected (index q))
  have exactState (q : ℕ) : V.state (stored q) =
      ⟨P.working, tail.family.reindex (fun _ => q), fun _ => tail.evaluation q, tail.bounds.reindex (fun _ => q)⟩ :=
    (states q).trans (selectedStates (index q))
  let controls : UniformFamilyControls (A.reindex index) := {
    start := 0
    start_bound := fun q => (A.test (index q)).geometry_backstep.le.trans ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun q => (A.test (index q)).path_backstep.trans (le_max_left _ _)
    polylogPower := A.polylogBound
    polylog_bound := fun q => A.polylog_bound (index q)
    bufferPower := A.bufferBound
    buffer_bound := fun q => A.buffer_bound (index q)
    sideWeight := parameters.side
    side_weight_bound := fun q => (geometry (index q)).2.1.le
    epsilon := parameters.epsilon
    epsilon_positive := fun j => ((geometry 0).1 j) ▸ (A.test 0).geometry.epsilon_positive j
    epsilon_fixed := fun q => (geometry (index q)).1 }
  have tailForward : (A.reindex index).UniformClockFreeThresholds :=
    forward.onCofinalInputs (tendsto_add_atTop_nat M) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun _ => rfl) le_rfl (fun e h => ⟨e, h, rfl⟩)
  have tailKeeps : tail.KeepsJoins :=
    ⟨fun q j => (keepsAnswer keepsO).1 (index q) j,
      fun q sign j u hf hA => (keepsAnswer keepsO).2 (index q) sign j u hf hA⟩
  let J := selectedHistoryFamilyOnReply tail tailKeeps stored
    (fun q => congrArg PacketPathState.request (exactState q))
    (fun q => by rw [exactState q]; exact HEq.rfl)
    (fun q => by rw [exactState q])
    tailForward clock controls (anchors.comp (tendsto_add_atTop_nat M)) (fun q => rates (index q))
  have labels : J.GrowthAt R growth := by
    intro L ext
    have paid := ext.refines.trans P.refines
    refine ⟨framePolyLabelGrowth_reindex answer.family answer.evaluation index L _ (measuredGrowth L paid), fun q => ?_⟩
    change PacketLabelGrowth (V.state (stored q)).family (V.state (stored q)).evaluation L _
    rw [states q]
    exact (history (index q)).growth L (((congrArg PacketPathState.request (selectedStates (index q))).symm) ▸ paid)
  refine ⟨M + N, J, ?_, labels, fun q => ?_⟩
  · refine ⟨⟨_, S, (fun q => (q + M) + N), (tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat M),
      ⟨sourceHistory, ?_, ?_⟩, certified⟩, ?_⟩
    · intro e held
      exact answer.retained_threshold_expressions e (names.symm ▸ held)
    · intro e held
      obtain ⟨t, paid, equal⟩ := answer.family_threshold_expressions e held
      exact ⟨t, names ▸ paid, equal⟩
    · exact fun L ext =>
        framePolyLabelGrowth_reindex answer.family answer.evaluation (fun q => q + M) L _
          (measuredGrowth L ext.refines)
  · have jAnchor := (aligned (q + M) (by omega)).trans (read (q + M)).2.1
    have same := concatenatePath (read (q + M)).1 (answer.same_inputs (q + M))
    have earlier : (S.family.test (q + M + N)).geometry.commonStart ≤ (answer.family.test (q + M)).geometry.commonStart := by
      rw [(S.family.test (q + M + N)).geometry_backstep, (answer.family.test (q + M)).geometry_backstep, jAnchor]
      exact sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
    have marks : (answer.evaluation (q + M)).lift = (S.evaluation (q + M + N)).lift := by
      funext sign j
      exact (answer.lifts (q + M) sign j).trans (congrFun (congrFun
        ((seedMarks (q + M)).trans (read (q + M)).2.2.2.1) sign) j)
    have domain : (answer.family.test (q + M)).ordinary.domain = (S.family.test (q + M + N)).ordinary.domain :=
      (congrArg OrdinaryTest.domain (ordinaryReply (q + M))).trans (read (q + M)).2.2.2.2.2.1
    have nested sign j := (answer.domain_subset (q + M) sign j).trans ((read (q + M)).2.2.2.2.2.2.1 sign j)
    rw [← Nat.add_assoc q M N]
    exact ⟨same, jAnchor, earlier, marks, domain, nested⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} (Ctx : PacketData C) (carried : CarriedHistories Ctx Ctx.availability)
  (plan : ∀ R, PlannedPacketRequest Out R) (growth : PacketRequest m n k b → ℝ)

variable (reserve : PacketRequest m n k b → ℝ) (nonnegative : ∀ R, 0 ≤ reserve R)

include carried

local notation "fitted" => fun R => planOnReservedNativeAnchorRoom (plan R) Ctx (reserve R) (nonnegative R)

/-- The measured analytic replies on native anchor plans realize the
actual certified aimed families with their target subsequences, lead
times, affine profiles and fixed output growth. The native demand
pays the Taylor order and the earlier backward range first.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:91–112,1131–1166,1211–1299;
04-calculus.tex:46–77,223–241,288–313,704–794. -/
theorem analyticAimedOnReservedNativeRoom_with_nativeSidePower
    {V : PacketAvailability Out (fitted)}
    (replies : CarriedReservedWorkingReplies Ctx.carrier (fitted) reserve nonnegative growth)
    (nativeTarget : ∀ R, PacketTargets Out ((fitted) R).working →
      PacketTargets C (Ctx.plan (reservedNativeAnchorDemand (plan R) (reserve R) (nonnegative R))).working)
    (point : ∀ R T, (nativeTarget R T).point = T.point)
    (lift : ∀ R T, (nativeTarget R T).lift = T.lift)
    (firstBand : Out.firstBand = C.firstBand)
    (flag : ∀ R {T : PacketTest F n b ((fitted) R).working}, PacketFlagEvaluation C T → PacketFlagEvaluation Out T)
    (flagLift : ∀ R {T : PacketTest F n b ((fitted) R).working} (E : PacketFlagEvaluation C T), (flag R E).lift = E.lift)
    (base : V.History → Ctx.availability.History)
    (store : ∀ R (h : AnalyticNativeHistory (K := Out) Ctx growth), h.state.request = ((fitted) R).working →
      (Ctx.availability.state h.native).request = (Ctx.plan (reservedNativeAnchorDemand (plan R) (reserve R) (nonnegative R))).working →
      (h.state.family.test ()).geometry.sidePower ≤
        ((Ctx.availability.state h.native).family.test ()).geometry.sidePower →
      ∃ stored : V.History, V.state stored = h.state ∧ base stored = h.native) :
    CertifiedAimedGrowthClause V Ctx.uniform_forward_anchors.rateConstant growth
      (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth) := by
  intro d M R T affine
  let nativeRequest := reservedNativeAnchorDemand (plan R) (reserve R) (nonnegative R)
  let native := nativeTarget R T
  have nativeAffine : ∀ q, OrdinaryConstraint b M (fun j => (native.point q (Fin.castAdd k j) : ℂ)) := by
    change ∀ q, OrdinaryConstraint b M (fun j => ((nativeTarget R T).point q (Fin.castAdd k j) : ℂ))
    rw [point R T]
    exact affine
  obtain ⟨σ, lead, S, mono, leadPositive, leadFar, tuned, reached, lifts, slow, constrained, certified, _, profiled⟩ :=
    Ctx.uniform_forward_anchors.forward_families.aimed d M nativeRequest native nativeAffine
  let x (q : ℕ) (i : Fin n) : ℝ := T.point (σ q) (Fin.castAdd k i)
  let centers (q : ℕ) := (S.family.test q).workingAnchor + lead q
  have nativeProfile : S.SlowValueOffsetProfile
      (fun q i => native.point (σ q) (Fin.castAdd k i)) centers := profiled
  have profiled₀ : S.SlowValueOffsetProfile x centers := by
    dsimp [x]
    rw [← point R T]
    exact nativeProfile
  have profile : S.ValueOffsetProfile x centers := by
    obtain ⟨φ, domain, start, center, range, values, controls, _⟩ := profiled₀
    exact ⟨φ, domain, start, center, range, values, controls⟩
  obtain ⟨K, bounded⟩ := isBounded_iff_forall_norm_le.mp ((fitted) R).working.ordinary.compact_closure.isBounded
  let B := max 0 K + ‖b‖
  have nonneg : 0 ≤ B := add_nonneg (le_max_left 0 _) (norm_nonneg _)
  have offsets (q : ℕ) : ‖x q - b‖ ≤ B := by
    have targetBound : ‖x q‖ ≤ max 0 K := by
      have h := bounded _ (subset_closure (T.ordinary_range (σ q)))
      apply (pi_norm_le_iff_of_nonneg (le_max_left 0 K)).2
      intro j
      have coordinate := (norm_le_pi_norm _ j).trans h
      simpa only [x, Complex.norm_real] using coordinate.trans (le_max_right 0 K)
    exact (norm_sub_le _ _).trans (add_le_add targetBound le_rfl)
  have ordinary := S.profile_rateGapOrdinaryGrowth profile nonneg offsets
  have controls := planOnReservedNativeAnchorRoom_controls (plan R) Ctx (reserve R) (nonnegative R)
  have admissionFit := controls.2.1
  have spare := controls.2.2
  have fit := (refines_replyReference ((fitted) R).working (nonnegative R)).trans admissionFit
  have jets : ((fitted) R).working.taylorOrder ≤ (Ctx.plan nativeRequest).working.jetOrder :=
    (nativeAnchorDemand_paysTaylor (replyReferenceRequest (plan R).working (reserve R) (nonnegative R))).trans
      (Ctx.plan nativeRequest).refines.2.2.2.2.2.2.2.2.1
  obtain ⟨taylor⟩ := S.profile_ordinaryTaylor profile nonneg offsets jets
  obtain ⟨N, J, certJ, growthJ, read⟩ := selectedAnalyticFamilyFromReservedReply_with_nativeSidePower carried growth ((fitted) R) (reserve R) (nonnegative R)
    admissionFit spare (replies R ℕ) (flag R) (flagLift R) base S (store R) certified ordinary taylor
  have cofinal := tendsto_add_atTop_nat N
  have slowJ := SelectedHistoryFamily.slowStrips_onCofinal (T := J) cofinal slow fit.2.2.2.2.2.2.2.2.2.2.1
    (fun q => (read q).2.1) (fun q => (read q).2.2.2.2.1.ge) (fun q => (read q).1.2.2.2.2.2.symm)
  have profileJ := SelectedHistoryFamily.slowValueOffsetProfile_onCofinal (T := J) cofinal profiled₀
    fit.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.1 (fun q => (read q).2.1) (fun q => (read q).2.2.1)
    (fun q => (read q).2.2.2.2.2) (fun q => (read q).1.2.2.2.2.2.symm)
  refine ⟨fun q => σ (q + N), fun q => lead (q + N), J,
    mono.comp (fun _ _ lt => Nat.add_lt_add_right lt N),
    fun q => leadPositive (q + N), leadFar.comp cofinal, ?_, ?_, ?_, slowJ, ?_, certJ, growthJ, ?_⟩
  · intro q
    rw [← (read q).1.2.2.2.2.1, (read q).2.1]
    exact tuned (q + N)
  · intro q
    rw [(read q).2.1]
    rw [← point R T]
    exact ((read q).1.input_eq _).symm.trans (reached (q + N))
  · intro q
    rw [(read q).2.2.2.1, firstBand, lifts (q + N), lift R T]
  · intro q z
    rw [← (read q).1.2.2.2.2.2]
    exact constrained (q + N) z
  · have centersJ : (fun q => (J.family.test q).workingAnchor + lead (q + N)) =
        centers ∘ (fun q => q + N) :=
      funext fun q => congrArg (fun u => u + lead (q + N)) (read q).2.1
    rw [centersJ]
    exact profileJ

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.RateFamilyPreparation Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} (Ctx : PacketData C) (carried : CarriedHistories Ctx Ctx.availability)
  (plan : ∀ R, PlannedPacketRequest Out R) (growth : PacketRequest m n k b → ℝ)

variable (reserve : PacketRequest m n k b → ℝ) (nonnegative : ∀ R, 0 ≤ reserve R)

include carried

/-- The native probe family fixes the actual ordinary room after the
analytic finite source inventory has been paid. Its attained real
inputs, cofinal free coordinates and scalar value-offset profiles are
preserved in the measured analytic reply on the selected smaller room.
Source: 02-flags.tex:288–320; 03-separation.tex:91–112,1146–1166,1288–1299;
04-calculus.tex:46–77,95–158,223–241,288–313,717–785. -/
theorem analyticProbesOnReservedNativeRoom_with_nativeBounds
    {plan' : ∀ R, PlannedPacketRequest Out R} {V : PacketAvailability Out plan'}
    (same : SameFrame C Out)
    (joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins)
    (replies : CarriedReservedWorkingReplies Ctx.carrier plan reserve nonnegative growth)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (flag : ∀ {R : PacketRequest m n k b} {T : PacketTest F n b R}, PacketFlagEvaluation C T → PacketFlagEvaluation Out T)
    (flagLift : ∀ {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketFlagEvaluation C T), (flag E).lift = E.lift)
    (base : V.History → Ctx.availability.History)
    (store : ∀ R (O : OrdinaryRoom n b), O.smaller ⊆ (plan R).working.ordinary.smaller →
      O.larger ⊆ (plan R).working.ordinary.larger →
      ∀ h : AnalyticNativeHistory (K := Out) Ctx growth, h.state.request = (plan R).working.withRoom O →
      h.state.request.Refines (Ctx.availability.state h.native).request →
      (Ctx.availability.state h.native).request.retainedJoins = h.state.request.retainedJoins →
      (h.state.family.test ()).geometry.sidePower ≤
        ((Ctx.availability.state h.native).family.test ()).geometry.sidePower →
      (∀ t : Space n, (fun j => (t j : ℂ)) ∈ h.state.request.ordinary.larger → t ∈ C.ordinaryDomain) →
      ∃ stored : V.History, V.state stored = h.state ∧ base stored = h.native)
    (K : Set (ComplexSpace n)) (compact : IsCompact K) (near : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause V Ctx.uniform_forward_anchors.rateConstant growth
      (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth) K := by
  intro regime d M R₀ noJoins
  let P := plan R₀
  let preparation := reservedNativeAnchorDemand P (reserve R₀) (nonnegative R₀)
  have joined : preparation.retainedJoins = ∅ := (joins R₀).trans noJoins
  obtain ⟨N₀, later⟩ := same.symm.regime_tail regime
  let nativeRegime := same.symm.regime regime (fun q => q + N₀) (fun _ _ lt => Nat.add_lt_add_right lt N₀) later
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let realPart : ComplexSpace n → Space n := fun z j => (z j).re
  have continuousReal : Continuous realPart := continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  have atCenter : center ∈ realPart ⁻¹' C.ordinaryDomain := by
    simpa [center, realPart] using C.ordinary_contains
  obtain ⟨radius, positive, insideBall⟩ :=
    Metric.mem_nhds_iff.mp ((C.ordinaryDomain_open.preimage continuousReal).mem_nhds atCenter)
  let localBox := K ∩ Metric.closedBall center (radius / 2)
  have localCompact : IsCompact localBox := compact.inter_right Metric.isClosed_closedBall
  have localNear : localBox ∈ 𝓝 center := inter_mem near (Metric.closedBall_mem_nhds _ (half_pos positive))
  have boxInside (t : Space n) (here : (fun j => (t j : ℂ)) ∈ localBox) : t ∈ C.ordinaryDomain := by
    have inRoom := insideBall (Metric.closedBall_subset_ball (half_lt_self positive) here.2)
    simpa [realPart] using inRoom
  obtain ⟨room, openRoom, germ, probes⟩ :=
    Ctx.uniform_forward_anchors.forward_families.probes localBox localCompact localNear nativeRegime d M preparation joined
  refine ⟨room ∩ Out.ordinaryDomain, openRoom.inter Out.ordinaryDomain_open,
    ⟨germ, Out.ordinary_contains⟩, ?_⟩
  intro t inRoom affine
  obtain ⟨_, W, S, targets, lead, grow, refines, Wjoins, Wroom, Wranges, leadPositive, leadFar, tuned,
    ordinaryTargets, reached, lifts, approximate, constrained, certified, _, profiled, indices, strict, free⟩ :=
    probes t inRoom.1 affine
  have paid := grow.refines.trans refines
  let admission := replyReferenceRequest P.working (reserve R₀) (nonnegative R₀)
  have admissionFit : admission.Refines W := (nativeAnchorDemand_refines admission).trans paid
  have fit : P.working.Refines W := (refines_replyReference P.working (nonnegative R₀)).trans admissionFit
  let output := planInOrdinaryRoom P W.ordinary fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fits : output.working.Refines W :=
    refines_requestWithRoom fit W.ordinary W.ordinary Subset.rfl Subset.rfl
  have before : (replyReferenceRequest output.working (reserve R₀) (nonnegative R₀)).Refines W :=
    refines_requestWithRoom admissionFit W.ordinary W.ordinary Subset.rfl Subset.rfl
  have width : (replyReferenceRequest output.working (reserve R₀) (nonnegative R₀)).backstep + 2 ≤ W.backstep :=
    paid.2.2.2.2.2.2.2.2.2.2.1
  have enough : output.working.taylorOrder ≤ W.jetOrder :=
    (nativeAnchorDemand_paysTaylor admission).trans paid.2.2.2.2.2.2.2.2.1
  have offset (q : ℕ) : ‖(fun _ : ℕ => t) q - b‖ ≤ ‖t - b‖ := le_rfl
  have ordinary := S.profile_rateGapOrdinaryGrowth profiled (norm_nonneg _) offset
  obtain ⟨taylor⟩ := S.profile_ordinaryTaylor profiled (norm_nonneg _) offset enough
  have response := reservedWorkingReply_inOrdinaryRoom (Ctx := Ctx) P W.ordinary fit.2.2.2.2.2.2.2.2.2.2.2.1
    fit.2.2.2.2.2.2.2.2.2.2.2.2.1 (reserve R₀) (nonnegative R₀) shape (replies R₀)
  obtain ⟨N, J, certJ, growthJ, read⟩ := selectedAnalyticFamilyFromReservedReply_with_nativeSidePower carried growth
    output (reserve R₀) (nonnegative R₀) before width
    (response ℕ) flag flagLift base S (fun h request native power => store R₀ W.ordinary
      fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1 h request (by rw [request, native]; exact fits)
      (by rw [request, native]; exact Wjoins.trans ((joins R₀).trans noJoins).symm) power
      (by
        intro t here
        rw [request] at here
        exact boxInside t (Wroom here))) certified ordinary taylor
  have admissible (q : ℕ) : targets.point q ∈ Out.realDomain := by
    apply (Out.real_domain_product (targets.point q)).mpr
    constructor
    · rw [funext (ordinaryTargets q)]
      exact inRoom.2
    · rw [free q]
      exact ((Out.real_domain_product _).mp (regime.admissible (indices q + N₀))).2
  have monotone : StrictMono (fun q : ℕ => q + N) := fun _ _ lt => Nat.add_lt_add_right lt N
  let T := same.targets (R := output.working) targets (fun q => q + N) monotone (fun q => admissible (q + N)) Subset.rfl
  have cofinal := tendsto_add_atTop_nat N
  have profileJ := SelectedHistoryFamily.valueOffsetProfile_onIndex (T := J) (index := fun q => q + N) profiled
    fits.2.2.2.2.2.2.2.2.1 fits.2.2.2.2.2.2.2.2.2.2.1 (fun q => (read q).2.1) (fun q => (read q).2.2.1)
    (fun q => (read q).2.2.2.2.2) (fun q => (read q).1.2.2.2.2.2.symm)
  refine ⟨R₀, output.working, J, T, fun q => lead (q + N), PacketRequest.GrowthExtension.refl R₀, output.refines,
    (joins R₀).trans noJoins, Wroom.trans Set.inter_subset_left, Wranges, fun q => leadPositive (q + N),
    leadFar.comp cofinal, ?_, fun q => ordinaryTargets (q + N), ?_, ?_, ?_, ?_, certJ, growthJ, ?_,
    fun q => indices (q + N) + N₀, fun _ _ lt => Nat.add_lt_add_right (strict (monotone lt)) N₀, fun q => free (q + N)⟩
  · intro q
    rw [← (read q).1.2.2.2.2.1, (read q).2.1]
    exact tuned (q + N)
  · intro q
    rw [(read q).2.1]
    exact ((read q).1.input_eq _).symm.trans (reached (q + N))
  · intro q
    have first : Out.firstBand = C.firstBand := Fin.ext (Out.firstBand_zero.trans C.firstBand_zero.symm)
    rw [(read q).2.2.2.1, first]
    exact lifts (q + N)
  · intro r ε positive small
    filter_upwards [cofinal.eventually (approximate r ε positive small)] with q approx
    intro z re im
    rw [← (read q).1.2.2.2.2.2]
    exact approx z (by simpa only [(read q).2.1] using re) im
  · intro q z
    rw [← (read q).1.2.2.2.2.2]
    exact constrained (q + N) z
  · have centers : (fun q => (J.family.test q).workingAnchor + lead (q + N)) =
        (fun q => (S.family.test q).workingAnchor + lead q) ∘ (fun q => q + N) :=
      funext fun q => congrArg (fun u => u + lead (q + N)) (read q).2.1
    rw [centers]
    exact profileJ

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates Set Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth}

namespace PreparedAnsweredSetup

variable (S : PreparedAnsweredSetup Ctx P)

/-- The histories of the new scalar. -/
abbrev supply : PacketAvailability Out S.plan := S.states.availability

/-- The context's history below a history of the new scalar. -/
def base (h : S.supply.History) : Ctx.availability.History := PreparedAnsweredHistory.native h

/-- The later families of the new scalar, prepared on those of the context. -/
abbrev PreparedRebases : Prop :=
  PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := Ctx) growth (V := S.supply) S.base

variable {S}

variable (S)

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) (order : ℕ)
  (coherence : PacketCoherence Out order S.plan)

end PreparedAnsweredSetup

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open private replyLifts from Hilbert16.CleanRoom.Tools.JointLawAnsweredRebase
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
/-! # Literal admission at a longer backstep -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}

def flagsOnReading {A B : ControlledPacketTests F b W ι} (same : A.test = B.test)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) (i : ι) : PacketFlagEvaluation C (B.test i) :=
  congrFun same i ▸ seed i

private theorem castFlagCutoffDomain {T U : PacketTest F n b W} (same : T = U)
    (E : PacketFlagEvaluation C T) (c : C.Cutoff) :
    (same ▸ E : PacketFlagEvaluation C U).cutoffDomain c = E.cutoffDomain c := by
  subst U
  rfl

private theorem castFlagCutoffJet {T U : PacketTest F n b W} (same : T = U)
    (E : PacketFlagEvaluation C T) (c : C.Cutoff) (word : List (ComplexDerivativeSlot (n + k))) :
    ((same ▸ E : PacketFlagEvaluation C U).cutoff c).jet word = (E.cutoff c).jet word := by
  subst U
  rfl

theorem castFlagLift {T U : PacketTest F n b W} (same : T = U)
    (E : PacketFlagEvaluation C T) : (same ▸ E : PacketFlagEvaluation C U).lift = E.lift := by
  subst U
  rfl

/-- The input tests and threshold determine the source side of the response.
The evaluated output family and all of its bounds stay fixed. -/
def FlagPacketResponse.onInputTests {A B : ControlledPacketTests F b W ι}
    (same : A.test = B.test) (threshold : A.threshold = B.threshold)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (O : FlagPacketResponse B (flagsOnReading same seed)) : FlagPacketResponse A seed where
  family := O.family
  evaluation := O.evaluation
  bounds := O.bounds
  same_inputs i := by rw [congrFun same i]; exact O.same_inputs i
  domain_subset i := by rw [congrFun same i]; exact O.domain_subset i
  side_weight i := by rw [congrFun same i]; exact O.side_weight i
  side_power i := by rw [congrFun same i]; exact O.side_power i
  epsilon i := by rw [congrFun same i]; exact O.epsilon i
  contours i := by rw [congrFun same i]; exact O.contours i
  side_defining i := by rw [congrFun same i]; exact O.side_defining i
  cutoff_overlap i c word z output input := by
    have domain := castFlagCutoffDomain (congrFun same i) (seed i) c
    have jet := castFlagCutoffJet (congrFun same i) (seed i) c word
    exact (O.cutoff_overlap i c word z output (domain.symm ▸ input)).trans (congrFun jet z)
  threshold := O.threshold
  threshold_expressions := by rw [threshold]; exact O.threshold_expressions
  seed_coverage i := by rw [congrFun same i]; exact O.seed_coverage i
  retained_threshold_expressions := by rw [threshold]; exact O.retained_threshold_expressions
  family_threshold_expressions := by rw [threshold]; exact O.family_threshold_expressions
  family_ready i := by rw [threshold, congrFun same i]; exact O.family_ready i
  family_logarithm i := by rw [congrFun same i]; exact O.family_logarithm i
  full_forward_ray i := by rw [congrFun same i]; exact O.full_forward_ray i
  lifts i sign j := (O.lifts i sign j).trans
    (congrFun (congrFun (castFlagLift (congrFun same i) (seed i)) sign) j)

end Hilbert16.Blueprint

open Hilbert16.Blueprint Hilbert16.CleanRoom Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

section RecordedThreshold

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W Q : PacketRequest m n k b} {ι : Type}

/-- Copy the comparison list of a family on the same paths. The controlled
ordinary derivatives are bounded on the entire original room, so the new
threshold can be used there. Source: `04-calculus.tex:46–77,110–127`. -/
noncomputable def withReadingThreshold (B : ControlledPacketTests F b Q ι)
    (A : ControlledPacketTests F b W ι) (paths : ∀ i, (B.test i).path = (A.test i).path) :
    ControlledPacketTests F b Q ι :=
  { B with
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun i e he => by
      rw [paths i]
      exact A.comparisons_diverge i e he
    ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound B.test A.threshold B.bufferBound B.buffer_bound
      (RateFamily.exists_derivative_bound B).choose fun i sign j z hz _ _ =>
        (RateFamily.exists_derivative_bound B).choose_spec i sign j z hz }

/-- A reply to a literal reference pays any controlled reading with the
same individual tests. Its reference uses the reading's own threshold. -/
theorem reservedReplies_on_preparedReading {plan : ∀ R, PlannedPacketRequest C R}
    {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
    {reserve : PacketRequest m n k b → ℝ} {nonnegative : ∀ R, 0 ≤ reserve R}
    (replies : CarriedReservedWorkingReplies chart plan reserve nonnegative growth)
    (R : PacketRequest m n k b) (A : ControlledPacketTests F b (plan R).working ι)
    (before : PreparedBefore (fun B => B.InAngularRooms ∧ chart.Carries B) A (reserve R))
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) :
    ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧ O.KeepsJoins ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
      ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O := by
  obtain ⟨positive, ⟨reference⟩⟩ := before
  let B : ControlledPacketTests F b (replyReferenceRequest (plan R).working (reserve R) (nonnegative R)) ι :=
    reference.reference
  have paths (i : ι) : (B.test i).path = (A.test i).path :=
    (congrArg PacketTest.path (reference.reads i)).symm
  let fixed := withReadingThreshold B A paths
  let fit := refines_replyReference (plan R).working (nonnegative R)
  let reading := fixed.weaken fit rfl
  have tests : A.test = reading.test := funext reference.reads
  let flags := Hilbert16.Blueprint.flagsOnReading tests seed
  have carried : chart.Carries fixed :=
    ⟨reference.admitted.2.tuned, reference.admitted.2.side_power,
      reference.admitted.2.references, reference.admitted.2.taylor⟩
  obtain ⟨O, cuts, keeps, grows, H, far, targets, losses⟩ :=
    replies R ι fixed reference.admitted.1 carried flags
  let output := O.onInputTests tests rfl seed
  refine ⟨output, cuts, ⟨?_, ?_⟩, fun L ext => grows L (ext.refines.trans (plan R).refines),
    H, far, ?_, losses⟩
  · intro i j
    rw [congrFun tests i]
    exact keeps.1 i j
  · intro i sign j u ho ha
    have later : ((reading.test i).geometry.room sign j).start < u := congrFun tests i ▸ ha
    exact (keeps.2 i sign j u ho later).trans
      (congrArg (fun T => (T.geometry.room sign j).good u) (congrFun tests i).symm)
  · intro i z ready
    have atRead : ForwardTarget reading H i z := by
      unfold ForwardTarget at ready ⊢
      rw [← congrFun tests i]
      exact ready
    obtain ⟨room, bound⟩ := targets i z atRead
    exact ⟨fun past => room (congrFun tests i ▸ past), bound⟩

end RecordedThreshold

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b}

/-- Planned responses and their growth use only the admission of the
selected finite request. The anchor production uses the same plans. -/
def packetDatumOnReservedCarriedHistories {C : PacketCore Tag F n b}
    (chart : FamilyCarrier C) (regime : PacketRegimeWitness C)
    (plan : ∀ R, PlannedPacketRequest C R)
    (ordinary : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ C.ordinaryDomain)
    (order : ℕ) (coherence : PacketCoherence C order plan) (V : PacketAvailability C plan)
    (U : UniformForwardAnchorProduction C plan V) (growth : PacketRequest m n k b → ℝ)
    (fixedGrowth : U.growthBound = growth)
    (reserve : PacketRequest m n k b → ℝ) (nonnegative : ∀ R, 0 ≤ reserve R)
    (replies : CarriedReservedWorkingReplies chart plan reserve nonnegative growth) : PacketData C where
  regime := regime
  plan := plan
  coherenceOrder := order
  coherence := coherence
  availability := V
  uniform_forward_anchors := U
  ordinary_room := ordinary
  independent_tests := fun R targets => by
    obtain ⟨I, _⟩ := V.through_anchors R targets
    exact ⟨I⟩
  carrier := chart
  familyReserve := reserve
  familyReserve_nonnegative := nonnegative
  familyRooms := fun R _ A => FamilyAdmittedAt chart A (reserve R)
  planned_response := fun R ι A _ rooms seed => (reservedReplies_on_preparedReading replies R A rooms.2.2 seed).choose
  planned_transition := fun R ι A _ rooms seed => (reservedReplies_on_preparedReading replies R A rooms.2.2 seed).choose_spec.1.1
  planned_background := fun R ι A _ rooms seed => (reservedReplies_on_preparedReading replies R A rooms.2.2 seed).choose_spec.1.2
  planned_growth := fun R ι A _ rooms seed L extension => by
    rw [fixedGrowth]
    exact (reservedReplies_on_preparedReading replies R A rooms.2.2 seed).choose_spec.2.2.1 L extension
  familyRooms_angular := fun _ _ _ admitted _ => admitted

theorem packetDatumOnReservedCarriedHistories_forward {C : PacketCore Tag F n b}
    (chart : FamilyCarrier C) (regime : PacketRegimeWitness C)
    (plan : ∀ R, PlannedPacketRequest C R)
    (ordinary : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ C.ordinaryDomain)
    (order : ℕ) (coherence : PacketCoherence C order plan) (V : PacketAvailability C plan)
    (U : UniformForwardAnchorProduction C plan V) (growth : PacketRequest m n k b → ℝ)
    (fixedGrowth : U.growthBound = growth)
    (reserve : PacketRequest m n k b → ℝ) (nonnegative : ∀ R, 0 ≤ reserve R)
    (replies : CarriedReservedWorkingReplies chart plan reserve nonnegative growth)
    (available : AvailabilityLabelGrowth V growth) (rate : ∀ R, PlanRateGap (plan R).toQuantitativePacketPlan) :
    let out := packetDatumOnReservedCarriedHistories chart regime plan ordinary order coherence V U growth
      fixedGrowth reserve nonnegative replies
    AvailabilityLabelGrowth out.availability out.uniform_forward_anchors.growthBound ∧ FullForwardData out := by
  intro out
  constructor
  · change AvailabilityLabelGrowth V U.growthBound
    rw [fixedGrowth]
    exact available
  · exact ⟨rate, fun R ι A _ rooms seed _ _ =>
      (reservedReplies_on_preparedReading replies R A rooms.2.2 seed).choose_spec.2.2.2⟩

variable {C : PacketCore Tag F n b}

theorem familyAdmittedAt_ofTests {W : PacketRequest m n k b} {ι : Type}
    {chart : FamilyCarrier C} {A B : ControlledPacketTests F b W ι} {reserve : ℝ}
    (admitted : FamilyAdmittedAt chart A reserve) (same : A.test = B.test) :
    FamilyAdmittedAt chart B reserve := by
  refine ⟨?_, admitted.2.1.of_tests same, ?_⟩
  · unfold ControlledPacketTests.InAngularRooms at *
    rw [← same]
    exact admitted.1
  · obtain ⟨nonnegative, ⟨earlier⟩⟩ := admitted.2.2
    exact ⟨nonnegative, ⟨⟨earlier.reference, earlier.admitted,
      fun i => (congrFun same i).symm.trans (earlier.reads i)⟩⟩⟩

open Hilbert16.CleanRoom.JointGrowth

namespace PreparedAnsweredSetup

variable {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

end PreparedAnsweredSetup

section SelectedMembers

variable {v : ℕ} {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

end SelectedMembers

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
