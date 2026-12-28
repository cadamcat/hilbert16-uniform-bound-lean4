import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAnalyticHistoriesOnNativeReply
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeStarts
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredRebase
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCertifiedReplyFamily
import Hilbert16.CleanRoom.Tools.JointLawCofinalForwardReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalProfileReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalRebaseReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawExactPlanJoins
import Hilbert16.CleanRoom.Tools.JointLawFamilySelection
import Hilbert16.CleanRoom.Tools.JointLawFittedFamilyReanchor
import Hilbert16.CleanRoom.Tools.JointLawFittedReplyReadback
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSelectedRooms
import Hilbert16.CleanRoom.Tools.JointLawReplyAnchorClock
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRetainOrdinary
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawSelectedProfileGrowth
import Hilbert16.CleanRoom.Tools.JointLawSelectedReplyFamily
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.JointLawWorkingReplyOnOrdinaryRoom
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Member data with a prescribed earlier admission -/

set_option autoImplicit false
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

/-- Read the profiled initial histories in the native anchor room. -/
theorem profiledReservedHistoriesOnNativeRoom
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
        (Ctx.plan (reservedNativeAnchorDemand (plan R) (reserve R) (nonnegative R))).working := by
  obtain ⟨I, native⟩ := profiledReservedHistoriesOnNativeRoom_with_sidePower Ctx carried plan growth reserve
    nonnegative reply R T contextTargets point band lifts flags sameLift rates d M affine
  exact ⟨I, fun q => (native q).1⟩

#print axioms profiledReservedHistoriesOnNativeRoom_with_sidePower
#print axioms planOnReservedNativeAnchorRoom_controls
#print axioms profiledReservedHistoriesOnNativeRoom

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

theorem plan_ordinary (R : PacketRequest m n k b) (t : Space n)
    (here : (fun j => (t j : ℂ)) ∈ (S.plan R).working.ordinary.larger) : t ∈ Out.ordinaryDomain := by
  obtain ⟨a, working, _⟩ := S.plan_working R
  exact P.ordinary a t (working.symm ▸ here)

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

#print axioms reservedWorkingReply_inOrdinaryRoom
#print axioms PreparedAnsweredSetup.replies
#print axioms PreparedAnsweredSetup.anchors_with_nativeBounds
#print axioms PreparedAnsweredSetup.anchors
#print axioms PreparedAnsweredSetup.states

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

/-- The selected common answer supplied by the initial law. -/
theorem commonPreparedAnswer_nonempty (S : PreparedListAnswers V L G) (R : PacketRequest m n k b) :
    Nonempty (CommonPreparedAnswer S R) := by
  obtain ⟨ceiling, positive, serveAll⟩ := S.initial R
  obtain ⟨_, _, _, _, _, serve⟩ := serveAll R (PacketRequest.SameItems.refl R)
  obtain ⟨a, working, on, same, later, joins, _⟩ := serve (R.lowerAngles ceiling positive)
    (R.sameBeforeCeiling_lowerAngles ceiling positive) fun j _ => R.lowerAngles_below ceiling positive j
  exact ⟨⟨a, working, on, same, (R.pays_lowerAngles ceiling positive).trans (pays_of_later later), joins⟩⟩

variable (S : PreparedListAnswers V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)

/-- Read the same common answer as a scalar answer of a selected occurrence. -/
def CommonPreparedAnswer.scalar {R : PacketRequest m n k b} (a : CommonPreparedAnswer S R) (e : Fin v) :
    (S.scalar shape carrier e).Answer :=
  ⟨⟨a.answer, (S.working a.answer).controls.ordinary⟩,
    S.on_subset a.answer _ _ (subset_univ _) a.on, Subset.rfl, Subset.rfl⟩

theorem CommonPreparedAnswer.working_scalar {R : PacketRequest m n k b} (a : CommonPreparedAnswer S R) (e : Fin v) :
    (S.scalar shape carrier e).working (a.scalar S shape carrier e) = a.working := a.common e

/-- All members select the original common answer before fitting its room. -/
def preparedMemberSetup (carried : CarriedHistories Ctx Ctx.availability)
    (select : ∀ R, CommonPreparedAnswer S R) (e : Fin v) :
    PreparedAnsweredSetup Ctx (S.scalar shape carrier e) where
  same := sameFrame_of_atom (L e)
  carried := carried
  shape := shape e
  rooms := by
    rintro ⟨⟨a, O⟩, on, small, large⟩ O' smaller larger
    exact ⟨⟨⟨a, O'⟩, on, smaller.trans small, larger.trans large⟩, rfl, rfl⟩
  first R := (select R).scalar S shape carrier e
  paid R := ((select R).working_scalar S shape carrier e).symm ▸ (select R).paid
  joins R := by rw [(select R).working_scalar S shape carrier e]; exact (select R).joins

/-- The actual member plans have one working request and one reserve. -/
theorem preparedMemberSetup_working (carried : CarriedHistories Ctx Ctx.availability)
    (select : ∀ R, CommonPreparedAnswer S R) (e : Fin v) (R : PacketRequest m n k b) :
    let a := select R
    let N := nativeAnchorDemand (replyReferenceRequest a.working (S.reserve a.answer) (S.reserve_nonnegative a.answer))
    let setup := preparedMemberSetup S shape carrier carried select e
    (setup.plan R).working = a.working.withRoom (Ctx.plan N).working.ordinary ∧ setup.reserve R = S.reserve a.answer := by
  intro a N setup
  have working : (setup.answerPlan R).working = a.working := (select R).working_scalar S shape carrier e
  have reserve : setup.reserve R = S.reserve a.answer := rfl
  refine ⟨?_, reserve⟩
  change (setup.answerPlan R).working.withRoom (Ctx.plan (setup.native R)).working.ordinary = _
  have demand : setup.native R = N := by
    dsimp [PreparedAnsweredSetup.native, reservedNativeAnchorDemand, N]
    rw [working]
    rfl
  rw [working, demand]

#print axioms commonPreparedAnswer_nonempty
#print axioms preparedMemberSetup
#print axioms preparedMemberSetup_working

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

/-- Register the response on the selected cofinal family of native paths. -/
theorem selectedAnalyticFamilyFromReservedReply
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
      (Ctx.availability.state h.native).request = W → ∃ stored : V.History,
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
          ((S.family.test (q + offset)).geometry.room sign j).domain :=
  selectedAnalyticFamilyFromReservedReply_with_nativeSidePower carried growth P extra positive admissionFit
    spare reply flag flagLift base S (fun h request native _ => store h request native) certified ordinary taylor

#print axioms selectedAnalyticFamilyFromReservedReply_with_nativeSidePower
#print axioms selectedAnalyticFamilyFromReservedReply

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

/-- Read the aimed families at their actual native anchor plans. -/
theorem analyticAimedOnReservedNativeRoom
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
      ∃ stored : V.History, V.state stored = h.state ∧ base stored = h.native) :
    CertifiedAimedGrowthClause V Ctx.uniform_forward_anchors.rateConstant growth
      (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth) :=
  analyticAimedOnReservedNativeRoom_with_nativeSidePower Ctx carried plan growth reserve nonnegative
    replies nativeTarget point lift firstBand flag flagLift base (fun R h request native _ => store R h request native)

#print axioms analyticAimedOnReservedNativeRoom_with_nativeSidePower
#print axioms analyticAimedOnReservedNativeRoom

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

/-- Register the measured probes on their selected native rooms. -/
theorem analyticProbesOnReservedNativeRoom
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
      ∃ stored : V.History, V.state stored = h.state ∧ base stored = h.native)
    (K : Set (ComplexSpace n)) (compact : IsCompact K) (near : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause V Ctx.uniform_forward_anchors.rateConstant growth
      (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth) K :=
  analyticProbesOnReservedNativeRoom_with_nativeBounds Ctx carried plan growth reserve nonnegative same joins
    replies shape flag flagLift base (fun R O smaller larger h request fits keep _ _ => store R O smaller larger h request fits keep)
    K compact near

#print axioms analyticProbesOnReservedNativeRoom_with_nativeBounds
#print axioms analyticProbesOnReservedNativeRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates Set Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth}

/-- The measured state and its original native history. -/
def PreparedAnsweredHistory.toNative (h : PreparedAnsweredHistory Ctx.availability P) :
    AnalyticNativeHistory (K := Out) Ctx growth :=
  ⟨h.state, h.native, h.origin, h.measured⟩

/-- A later start of a state on an answered request. Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
theorem PreparedAnsweredHistory.onStartRestriction (h : PreparedAnsweredHistory Ctx.availability P) {start anchor : ℝ}
    (Q : PacketFamilyStartRestriction h.state.family h.state.evaluation h.state.bounds (fun _ => start) (fun _ => anchor))
    (laterStart : (h.state.family.test ()).geometry.commonStart ≤ start)
    (laterAnchor : (h.state.family.test ()).workingAnchor ≤ anchor) :
    ∃ h' : PreparedAnsweredHistory Ctx.availability P,
      h'.state = ⟨h.state.request, Q.controlled.family, Q.evaluation, Q.differentiated.bounds⟩ ∧ h'.native = h.native := by
  let moved := AnalyticNativeHistory.withStartRestriction h.toNative Q laterStart laterAnchor
  exact ⟨⟨h.answer, Q.controlled.family, Q.evaluation, Q.differentiated.bounds, h.native,
    h.fit, h.joins, moved.origin, moved.growth⟩, rfl, rfl⟩

namespace PreparedAnsweredSetup

variable (S : PreparedAnsweredSetup Ctx P)

/-- The histories of the new scalar. -/
abbrev supply : PacketAvailability Out S.plan := S.states.availability

/-- The context's history below a history of the new scalar. -/
def base (h : S.supply.History) : Ctx.availability.History := PreparedAnsweredHistory.native h

/-- The selected families of the new scalar lie on cofinal parts of certified families of the context and have its
fixed growth. Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:288–304`. -/
def certified (R : PacketRequest m n k b)
    (T : SelectedHistoryFamily S.supply Ctx.uniform_forward_anchors.rateConstant R) : Prop :=
  Ctx.uniform_forward_anchors.CofinalTransportCertificate S.base T growth

/-- The later families of the new scalar, prepared on those of the context. -/
abbrev PreparedRebases : Prop :=
  PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := Ctx) growth (V := S.supply) S.base

variable {S}

theorem PreparedRebases.withDomains (prepare : S.PreparedRebases) :
    RebaseWithRoomInclusions S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified True :=
  PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains growth PreparedAnsweredHistory.toNative (fun _ => rfl) (fun _ => rfl)
    (fun old h native request => PreparedAnsweredSetup.stored old.answer h request
      (by rw [native]; exact old.fit) (by rw [native]; exact old.joins)) prepare

theorem PreparedRebases.clause (prepare : S.PreparedRebases) :
    CertifiedRebaseClause S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified :=
  prepare.withDomains.clause

variable (S)

/-- The probes of the context at the answers of the new scalar.
Source: `02-flags.tex:288–320`; `03-separation.tex:1146–1166,1288–1299`; `04-calculus.tex:46–77,717–785`. -/
theorem probes (K : Set (ComplexSpace n)) (compact : IsCompact K) (near : K ∈ nhds (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified K := by
  refine analyticProbesOnReservedNativeRoom Ctx S.carried S.answerPlan growth S.reserve S.reserve_nonnegative
    S.same S.joins S.answerReplies S.shape
    (fun E => S.same.flag E) (fun _ => rfl) S.base ?_ K compact near
  intro R O small large h request fit joins
  obtain ⟨a, atRoom, _⟩ := S.rooms (S.first R) O small large
  have eq : h.state.request = P.working a := request.trans atRoom.symm
  exact PreparedAnsweredSetup.stored a h eq (eq ▸ ControlFit.of_refines fit) (eq ▸ joins)

/-- Target points at the selected admission on the context. -/
def nativeTargets (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working) :
    PacketTargets C (Ctx.plan (S.native R)).working :=
  S.same.symm.targets T id strictMono_id (fun q => S.same.symm.inside (T.point_admissible q)
    (Ctx.ordinary_room (S.native R) _
      ((S.plan R).working.ordinary.closure_inside (subset_closure (T.ordinary_range q))))) Subset.rfl

/-- The selected native aimed families are admitted before the literal read.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:1131–1166,1288–1299`;
`04-calculus.tex:704–794`. -/
theorem aimed : CertifiedAimedGrowthClause S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified := by
  refine analyticAimedOnReservedNativeRoom Ctx S.carried S.answerPlan growth S.reserve S.reserve_nonnegative
    S.replies S.nativeTargets (fun _ _ => rfl) (fun _ _ => rfl)
    S.same.firstBand (fun _ {_} E => S.same.flag E) (fun _ {_} _ => rfl) S.base ?_
  intro R h request native
  obtain ⟨a, atPlan, _⟩ := S.plan_working R
  have actual := request.trans atPlan.symm
  have fit := (refines_replyReference (S.plan R).working (S.reserve_nonnegative R)).trans
    (planOnReservedNativeAnchorRoom_controls (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)).2.1
  refine PreparedAnsweredSetup.stored a h actual ?_ ?_
  · rw [atPlan, native]
    exact ControlFit.of_refines fit
  · rw [atPlan, native]
    exact Ctx.availability.initial_joins (S.native R)

/-- All family clauses. -/
theorem families (prepare : S.PreparedRebases) :
    ForwardFamilyClauses S.supply Ctx.uniform_forward_anchors.rateConstant growth S.certified :=
  ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause S.supply _ growth S.certified prepare.clause,
    S.probes, S.aimed, prepare.clause⟩

/-- The anchors of the context for targets in an affine ordinary subspace.
Source: `03-separation.tex:78–112,1211–1287,1335–1381`; `04-calculus.tex:34–77,288–304,704–794`. -/
theorem subspace (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (S.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤
          Ctx.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      ∃ history : ℕ → S.supply.History, ∀ q,
        (S.supply.state (history q)).request = (S.plan R).working ∧
        HEq ((S.supply.state (history q)).family.test ()) (I.family.test q) ∧
        ((S.supply.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth (S.supply.state (history q)).family (S.supply.state (history q)).evaluation L (growth L) := by
  obtain ⟨I, history, exact, _⟩ := S.anchors R T d M affine
  refine ⟨I.anchors, ⟨I.profile⟩, I.ordinary, ⟨I.bounds⟩, ⟨I.geometry⟩, I.forward, I.rate,
    fun L ext => I.labelGrowth L (ext.refines.trans (S.plan R).refines), history, fun q => ?_⟩
  have state : S.supply.state (history q) = polynomialAnchorState I.anchors I.bounds q := exact q
  rw [state]
  exact ⟨rfl, HEq.rfl, rfl, fun L ext => polynomialAnchorState_growth I.anchors I.bounds q L _
    (I.labelGrowth L (ext.refines.trans (S.plan R).refines))⟩

/-- The uniform anchor production of the new scalar.
Source: `03-separation.tex:78–112,1131–1166,1211–1287,1335–1392`; `04-calculus.tex:34–77,288–304,704–794`. -/
def production (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) :
    UniformForwardAnchorProduction Out S.plan S.supply where
  targets _ := regime.targets_nonempty _
  growthBound := growth
  growthBound_sameShape := S.shape
  rateConstant := Ctx.uniform_forward_anchors.rateConstant
  rateConstant_positive := Ctx.uniform_forward_anchors.rateConstant_positive
  produce R T := by
    obtain ⟨I, _, _, bounds, geometry, forward, rate, grows, history, read⟩ :=
      S.subspace 0 Fin.elim0 R T fun _ j => Fin.elim0 j
    exact ⟨I, bounds, geometry, forward, rate, grows, history, read⟩
  next_growth := S.states.availability_growth.next
  subspace_produce := S.subspace
  certified := S.certified
  certified_background R T _ := by
    have answered : P.working (PreparedAnsweredHistory.answer (T.history 0)) = R := T.request 0
    exact answered ▸ P.background _
  certified_background_later R T _ Q later _ fit := by
    have paid (a : P.Answer) (answered : P.working a = R) : BackgroundRoomFits Out (R.withRoom Q.ordinary) Q := by
      subst answered
      exact P.later_background a later fit
    exact paid _ (T.request 0)
  certified_growth _ _ h := h.2
  forward_families := S.families prepare

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) (order : ℕ)
  (coherence : PacketCoherence Out order S.plan)


#print axioms PreparedAnsweredSetup.PreparedRebases.withDomains
#print axioms PreparedAnsweredSetup.probes
#print axioms PreparedAnsweredSetup.aimed
#print axioms PreparedAnsweredSetup.production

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

set_option maxHeartbeats 8000000 in
/-- The later families of the new scalar, on the later families of the context.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem PreparedAnsweredSetup.preparedRebases_withHistoryRegistration (S : PreparedAnsweredSetup Ctx P)
    {availability : PacketAvailability Out S.plan}
    (readHistory : availability.History → PreparedAnsweredHistory Ctx.availability P)
    (stateRead : ∀ h, availability.state h = (readHistory h).state)
    (register : ∀ (old : availability.History) (a : P.Answer)
      (h : AnalyticNativeHistory (K := Out) Ctx growth), h.state.request = P.working a →
      ControlFit (P.working a) (Ctx.availability.state h.native).request →
      (Ctx.availability.state h.native).request.retainedJoins = (P.working a).retainedJoins →
      (h.state.family.test ()).geometry.sidePower ≤
        ((Ctx.availability.state h.native).family.test ()).geometry.sidePower →
      (P.working a).ordinary.larger ⊆ (availability.state old).request.ordinary.larger →
      ∃ saved : availability.History, availability.state saved = h.state ∧ (readHistory saved).native = h.native)
    (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors) :
    PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := Ctx) growth (V := availability)
      (fun h => (readHistory h).native) := by
  intro R old certificate Q later _ range fit _
  obtain ⟨⟨W₀, native, index, cofinal, image, certified⟩, _⟩ := certificate
  let h (q : ℕ) : PreparedAnsweredHistory Ctx.availability P := readHistory (old.history q)
  have requests (q : ℕ) : P.working (h q).answer = R :=
    (congrArg PacketPathState.request (stateRead (old.history q))).symm.trans (old.request q)
  have readTests (q : ℕ) : HEq ((h q).state.family.test ()) (old.family.test q) := by
    change HEq (((readHistory (old.history q)).state.family.test ())) (old.family.test q)
    rw [← stateRead (old.history q)]
    exact old.tests q
  have below (q : ℕ) : (h q).native = native.history (index q) := image.1 q
  have nativeRequest (q : ℕ) : (Ctx.availability.state (h q).native).request = W₀ := by
    rw [below q]
    exact native.request (index q)
  have fit₀ : ControlFit R W₀ := requests 0 ▸ nativeRequest 0 ▸ (h 0).fit
  have joins₀ : W₀.retainedJoins = R.retainedJoins := requests 0 ▸ nativeRequest 0 ▸ (h 0).joins
  have nativeTest (q : ℕ) : HEq ((Ctx.availability.state (h q).native).family.test ()) (native.family.test (index q)) := by
    rw [below q]
    exact native.tests (index q)
  have read (q : ℕ) := (h q).origin.read (T := old.family.test q) (requests q) (readTests q) (nativeRequest q) (nativeTest q)
  have marks (q : ℕ) : (old.evaluation q).lift = (native.evaluation (index q)).lift := by
    have first : ((h q).state.evaluation ()).lift = (old.evaluation q).lift :=
      (congrArg (fun state : PacketPathState Out => (state.evaluation ()).lift)
        (stateRead (old.history q))).symm.trans (old.lifts q)
    have second : ((Ctx.availability.state (h q).native).evaluation ()).lift = (native.evaluation (index q)).lift := by
      rw [below q]
      exact native.lifts (index q)
    exact first.symm.trans ((h q).origin.lifts.trans second)
  -- the later answer
  obtain ⟨a, paid, extension, joins, fits⟩ := P.later (h 0).answer Q ((requests 0).symm ▸ later)
  rw [requests 0] at extension fits
  obtain ⟨large, fitted⟩ := fits fit
  let W := P.admission a
  let readFit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  have extendsAdmission : LaterRequestExtension R W := ⟨extension.1.trans readFit, extension.2⟩
  -- the later family of the context
  let cap (j : Fin m) : ℝ := if j ∈ R.retainedJoins then W₀.maximumJoinEpsilon j else old.controls.epsilon j / 2
  have positive (j : Fin m) : 0 < cap j := by
    dsimp only [cap]
    split
    · exact W₀.maximumJoinEpsilon_positive j
    · exact half_pos (old.controls.epsilon_positive j)
  let demand := controlDemand W₀ W W₀.ordinary cap positive
  have nativeLater : LaterRequestExtension W₀ demand :=
    controlDemand_later fit₀ joins₀ W extendsAdmission W₀.ordinary Set.Subset.rfl Set.Subset.rfl cap positive
      (fun j held => (if_pos held).ge)
  obtain ⟨B, refines, _, _, nativeJoins, _, shift, nonnegative, _, moved⟩ := rebases.onCofinal native certified index cofinal
    nativeLater (controlDemand_held W₀ W W₀.ordinary cap positive)
    (fun i sign j z inside => ((native.family.test i).room_ordinary_range inside).2)
    (controlDemand_room C W₀ W W₀.ordinary cap positive) (controlDemand_background C W₀ W W₀.ordinary cap positive)
  obtain ⟨next, nextCertified, _, _, successor, names, clock, phase, _, _⟩ := moved shift le_rfl
  let N := next.reindexCofinal index cofinal
  have capped (i : ℕ) (j : Fin m) (unheld : j ∉ R.retainedJoins) :
      2 * (N.family.test i).geometry.epsilon j ≤ (old.family.test i).geometry.epsilon j := by
    have small : (N.family.test i).geometry.epsilon j ≤ old.controls.epsilon j / 2 :=
      ((N.family.test i).join_epsilon_guard j).trans ((refines.2.2.2.2.2.1 j).trans
        ((min_le_right _ _).trans (if_neg unheld).le))
    rw [old.controls.epsilon_fixed i j]
    linarith
  obtain ⟨E, seed, delay, tests, angular, readE, inside, kept⟩ := laterTests_inside_earlier (joins := R.retainedJoins)
    S.same old.family (fun q => (old.evaluation q).flag) old.forward old.controls.side_weight_bound N shift
    (fun i => (successor i).2.1.trans_le (add_le_add_left (read i).2.1 shift))
    (fun i => concatenatePath (by
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := (read i).1
      exact ⟨p1.symm, p2.symm, p3.symm, p4.symm, p5.symm, p6.symm⟩) (successor i).1)
    (fun i => (successor i).2.2.1.trans (marks i).symm)
    (fun i j held => ((successor i).2.2.2 false j (joins₀.symm ▸ held)).1.trans ((read i).2.2.2.1 j).symm)
    (fun i sign j held u past earlier => (((successor i).2.2.2 sign j (joins₀.symm ▸ held)).2.1 u
      (((N.family.test i).geometry.common_start sign j).trans_lt past)
      (((native.family.test (index i)).geometry.common_start sign j).trans_lt ((read i).2.2.1.trans_lt earlier))).trans
      ((read i).2.2.2.2 sign j u earlier).symm) capped
  -- the tests in the room of the later answer
  have rangeE : PacketFamilyOrdinaryRange E W.ordinary := by
    intro i sign j z here
    rw [← (tests.path i).2.2.2.2.2]
    exact large (range i sign j z (inside i sign j here))
  have fitE : ControlFit W B := (controlDemand_fit W₀ W W₀.ordinary cap positive).trans (ControlFit.of_refines refines)
  obtain ⟨admitted, flags, angular, taylorA, readA, keptA, collarsA⟩ := prepareLaterNativeFamily_at_bounded_anchors old.family
    (testsAtControls W E rangeE) (testsAtControls_angular rangeE angular) (fun i => flagAtControls W (rangeE i) (seed i))
    fitE.refines ((controlDemand_paysTaylor W₀ W W₀.ordinary cap positive).trans refines.2.2.2.2.2.2.2.2.1) delay
    tests.anchors tests.path tests.angles (fun i sign j held u past _ => tests.contours i sign j held u past)
  let A := P.reading a admitted
  let outSeed (i : ℕ) : PacketFlagEvaluation Out (A.test i) := weakenFlag (S.same.flag (flags i)) readFit
  have rooms : A.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines readFit (fun _ => rfl) angular
  have pathA (i : ℕ) : SamePacketPath (N.family.test i) (A.test i) := concatenatePath (kept i).1 (keptA i).1
  have anchorA (i : ℕ) : (N.family.test i).workingAnchor ≤ (A.test i).workingAnchor := (kept i).2.1.trans (keptA i).2.1
  have readBefore : RoomComparisonReadback N.family admitted := readE.trans (RoomComparisonReadback.trans
    (B := testsAtControls W E rangeE) ⟨rfl, fun _ _ _ => Set.Subset.rfl, fun _ _ _ _ _ => rfl, fun _ => le_rfl⟩ readA)
  have held : Ctx.carrier.Carries admitted := S.carried.carries_family N.history N.request N.tests id pathA (fun i => by
    rw [(N.family.test (id i)).geometry_backstep, (admitted.test i).geometry_backstep]
    exact sub_le_sub (anchorA i) fitE.backstep) readBefore.side_power taylorA
  have readN : RoomComparisonReadback N.family A := readBefore.trans
    ⟨rfl, fun i _ _ _ here => (admitted.test i).weaken_domain_subset readFit here,
      fun _ _ _ _ _ => rfl, fun _ => le_rfl⟩
  have fitWorking : ControlFit (P.working a) B := (ControlFit.of_refines readFit).trans fitE
  obtain ⟨O, family, _, grows, far, common, targets, _⟩ := P.reply a ℕ admitted angular held outSeed
  have startA (i : ℕ) : (E.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    have earlier : (E.test i).geometry.commonStart ≤ (admitted.test i).geometry.commonStart := by
      rw [(E.test i).geometry_backstep, (admitted.test i).geometry_backstep]
      exact sub_le_sub (keptA i).2.1 fitE.backstep
    exact earlier.trans ((admitted.test i).commonStart_le_weakenCut readFit)
  obtain ⟨history, projected, states⟩ := analyticHistories_onNativeReply N.family N.history N.request N.tests
    fitWorking.backstep A outSeed pathA anchorA
    (fun i => (keptA i).2.2.2.2.2.1.trans ((kept i).2.2.1.trans (N.lifts i).symm))
    (fun i => (keptA i).2.2.2.2.2.2.1.trans (kept i).2.2.2.1)
    (fun i sign j u past => (congrFun ((keptA i).2.2.2.2.2.2.2 sign j) u).trans
      ((kept i).2.2.2.2 sign j u ((startA i).trans_lt past))) O (O.keepsJoins_of_family_eq family) grows
  have stored (i : ℕ) : ∃ saved : availability.History,
      (readHistory saved).native = next.history (index i) ∧
      availability.state saved =
        ⟨P.working a, O.family.reindex (fun _ => i), fun _ => O.evaluation i, O.bounds.reindex (fun _ => i)⟩ := by
    have linked : (Ctx.availability.state (history i).native).request = B := by
      rw [projected i]
      exact N.request i
    have power : ((history i).state.family.test ()).geometry.sidePower ≤
        ((Ctx.availability.state (history i).native).family.test ()).geometry.sidePower := by
      have readPower : (N.family.test i).geometry.sidePower =
          ((Ctx.availability.state (N.history i)).family.test ()).geometry.sidePower :=
        state_read (N.request i) (N.tests i)
          (fun _ T => (N.family.test i).geometry.sidePower = T.geometry.sidePower) rfl
      rw [states i, projected i]
      exact (O.side_power i).trans_le ((readN.side_power i).trans readPower.le)
    have room : (P.working a).ordinary.larger ⊆ (availability.state (old.history 0)).request.ordinary.larger := by
      rw [old.request 0]
      exact extension.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨saved, state, below⟩ := register (old.history 0) a (history i)
      (congrArg PacketPathState.request (states i))
      (by rw [linked]; exact fitWorking) (by rw [linked]; exact nativeJoins) power room
    exact ⟨saved, below.trans (projected i), state.trans (states i)⟩
  choose saved projects exact using stored
  obtain ⟨reply, replyFamily, evaluation, _, _, growthAt, replyCertificate⟩ :=
    certifiedFamily_of_selected_reply_onCofinal next nextCertified index cofinal A rooms fitWorking.backstep paid.refines
      pathA anchorA (fun e here => ⟨e, readN.threshold ▸ here, rfl⟩) (fun e here => ⟨e, readN.threshold.symm ▸ here, rfl⟩)
      O (O.keepsJoins_of_family_eq family) saved (fun h => (readHistory h).native) projects exact growth grows
  obtain ⟨liftRead, growthRead⟩ := replyLifts replyFamily evaluation
  obtain ⟨forward, replyPhase, expressions, replyClock⟩ := fittedReply_readback readN pathA anchorA fitWorking.backstep
    N.forward phase (fun e here => by
      obtain ⟨t, member, same⟩ := image.2.2 e here
      obtain ⟨t', member', same'⟩ := names t member
      exact ⟨t', member', same.trans same'⟩) clock O
  have onTests : reply.family = A := replyFamily.trans family
  have pathOld (i : ℕ) : SamePacketPath (old.family.test i) (A.test i) := concatenatePath (tests.path i) (keptA i).1
  refine ⟨P.working a, ⟨{
    refines := paid.refines
    extension := extension
    fit := fitted
    retained := joins
    collar := paid.collar
    inputFamily := A
    seed := outSeed
    response := O
    reply := reply
    onReply := replyFamily
    certificate := replyCertificate
    grows := growthAt
    workingGrowth := fun L small => growthRead L _ (grows L small)
    forward := forward
    targetThreshold := far
    numerical := common
    targets := targets
    delay := max delay (max 0 ((requestAtControls W B).backstep - R.backstep))
    anchors := fun i => (keptA i).2.2.2.1
    path := onTests.symm ▸ pathOld
    lifts := fun i => ?_
    joins := ?_
    expressions := replyFamily.symm ▸ expressions
    clock := replyFamily.symm ▸ replyClock
    phase := replyFamily.symm ▸ replyPhase
    rooms := ?_ }⟩⟩
  · rw [liftRead i]
    funext sign j
    exact (O.lifts i sign j).trans (congrFun (congrFun
      ((keptA i).2.2.2.2.2.1.trans (tests.lifts i)) sign) j)
  · rw [onTests]
    intro i sign j held
    refine ⟨(congrFun (keptA i).2.2.2.2.2.2.1 j).trans (tests.angles i j held), fun u past _ => ?_,
      fun z here _ => collarsA i sign j held ((admitted.test i).weaken_collar_subset readFit here)⟩
    exact (congrFun ((keptA i).2.2.2.2.2.2.2 sign j) u).trans (tests.contours i sign j held u
      ((startA i).trans_lt (((A.test i).geometry.common_start sign j).symm.trans_lt past)))
  · rw [onTests]
    exact fun i sign j z here _ => inside i sign j (readA.domains i sign j ((admitted.test i).weaken_domain_subset readFit here))

/-- Register the later answers on the native histories of the selected context. -/
theorem PreparedAnsweredSetup.preparedRebases (S : PreparedAnsweredSetup Ctx P)
    (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors) : S.PreparedRebases :=
  S.preparedRebases_withHistoryRegistration (availability := S.supply) id (fun _ => rfl)
    (fun _ a h request fit joins _ _ => PreparedAnsweredSetup.stored a h request fit joins) rebases

#print axioms PreparedAnsweredSetup.preparedRebases_withHistoryRegistration
#print axioms PreparedAnsweredSetup.preparedRebases

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
/-! # Literal admission at a longer backstep -/

set_option autoImplicit false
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

#print axioms reservedReplies_on_preparedReading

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

/-- The selected scalar uses the context chart restricted to its own domain. -/
def chart : FamilyCarrier Out := Ctx.carrier.onFrame S.same

theorem chart_projects {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι} (carried : S.chart.Carries B) : Ctx.carrier.Carries B :=
  ⟨carried.tuned, carried.side_power,
    fun i u ready => ⟨(carried.references i u ready).1.1, (carried.references i u ready).2⟩,
    carried.taylor⟩

/-- The planned replies use the earlier carriage of the selected chart. -/
theorem outputReplies : CarriedReservedWorkingReplies S.chart S.plan S.reserve S.reserve_nonnegative growth := by
  intro R ι B rooms carried
  exact S.replies R ι B rooms (S.chart_projects carried)

/-- The datum built from the measured histories and the shared admission. -/
def datum (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
    (order : ℕ) (coherence : PacketCoherence Out order S.plan) : PacketData Out :=
  packetDatumOnReservedCarriedHistories S.chart regime S.plan S.plan_ordinary order coherence S.supply
    (S.production regime prepare) growth rfl S.reserve S.reserve_nonnegative S.outputReplies

/-- The estimates and family certificates read the same datum as complex continuation. -/
theorem receipts (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
    (order : ℕ) (coherence : PacketCoherence Out order S.plan)
    (lifts : Nonempty (RoomComplexPathSupply Out (S.datum regime prepare order coherence))) :
    DatumReceipts (S.datum regime prepare order coherence) := by
  refine ⟨lifts, ?_, CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions prepare.withDomains,
    packetDatumOnReservedCarriedHistories_forward S.chart regime S.plan S.plan_ordinary order coherence
      S.supply (S.production regime prepare) growth rfl S.reserve S.reserve_nonnegative S.outputReplies
      S.states.availability_growth S.plan_rates⟩
  apply certifiedStartRestrictions_of_cofinalTransport Ctx.uniform_forward_anchors _ S.base (fun _ _ => Iff.rfl)
  intro h start anchor Q laterStart laterAnchor
  exact PreparedAnsweredHistory.onStartRestriction h Q laterStart laterAnchor

end PreparedAnsweredSetup

section SelectedMembers

variable {v : ℕ} {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

/-- The selected member data and their common plan, using the earlier
carriage of the selected member. -/
def PreparedMemberDatumPlans (S : PreparedListAnswers V L G) (e₀ : Fin v) : Prop :=
  ∃ D : ∀ e, PacketData (L e).core,
    (∀ e, DatumReceipts (D e)) ∧ (∀ e, (D e).uniform_forward_anchors.growthBound = G e) ∧
    (∀ {Q : PacketRequest m n k b} {ι' : Type} (B : ControlledPacketTests F b Q ι'),
      (D e₀).carrier.Carries B → V.carrier.Carries B) ∧
    ∀ R, Nonempty (PreparedListJointPlan S D R)

#print axioms PreparedAnsweredSetup.datum
#print axioms PreparedAnsweredSetup.receipts

end SelectedMembers

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
