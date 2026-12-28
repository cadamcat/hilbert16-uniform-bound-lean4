import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAnalyticHistoriesOnNativeReply
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCertifiedReplyFamily
import Hilbert16.CleanRoom.Tools.JointLawCofinalRebaseReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFittedFamilyReanchor
import Hilbert16.CleanRoom.Tools.JointLawFittedReplyReadback
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialReplyHistoryExact
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The later families of a scalar with answered requests

A later finite request first takes its later answer. The context then continues its own family at raised controls,
in its own ordinary room and with angles at most half the earlier ones at the joins which are not yet retained. Its
tests are fitted inside the bands of the earlier family of the scalar. The values of the earlier family lie in the
ordinary room of the later request, so that the later answer holds on these tests.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : ScalarAnswers Ctx.carrier Out growth}

/-- Read a state on the context at the member of a family which it represents. -/
theorem PolynomialStateOnContext.read {R U W : PacketRequest m n k b} {H : PacketPathState Out}
    {N : PacketTest F n b U} {marks : Bool → Fin m → Tag} (origin : PolynomialStateOnContext H N marks)
    {T : PacketTest F n b R} (request : H.request = R) (test : HEq (H.family.test ()) T)
    {N' : PacketTest F n b W} (nativeRequest : U = W) (native : HEq N N') :
    SamePacketPath N' T ∧ N'.workingAnchor ≤ T.workingAnchor ∧ N'.geometry.commonStart ≤ T.geometry.commonStart ∧
      (∀ j, T.geometry.epsilon j = N'.geometry.epsilon j) ∧
      ∀ sign j u, T.geometry.commonStart < u → (T.geometry.room sign j).good u = (N'.geometry.room sign j).good u := by
  obtain ⟨r, family, evaluation, bounds⟩ := H
  change r = R at request
  subst request
  subst nativeRequest
  obtain rfl := eq_of_heq test
  obtain rfl := eq_of_heq native
  exact ⟨origin.path, origin.anchor, origin.start, origin.angles, origin.good⟩

private theorem replyLifts {W : PacketRequest m n k b} {A A' : ControlledPacketTests F b W ℕ}
    {E : ∀ i, PacketEvaluation Out (A.test i)} {E' : ∀ i, PacketEvaluation Out (A'.test i)}
    (family : A = A') (evaluation : HEq E E') :
    (∀ i, (E i).lift = (E' i).lift) ∧ ∀ L c, PacketLabelGrowth A' E' L c → PacketLabelGrowth A E L c := by
  cases family
  cases evaluation
  exact ⟨fun _ => rfl, fun _ _ h => h⟩

set_option maxHeartbeats 4000000 in
/-- The later families of the new scalar, on the later families of the context.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem AnsweredSetup.preparedRebases (S : AnsweredSetup Ctx P)
    (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors) : S.PreparedRebases := by
  intro R old certificate Q later _ range fit _
  obtain ⟨⟨W₀, native, index, cofinal, image, certified⟩, _⟩ := certificate
  let h (q : ℕ) : AnsweredHistory Ctx.availability P := old.history q
  have requests (q : ℕ) : P.working (h q).answer = R := old.request q
  have below (q : ℕ) : (h q).native = native.history (index q) := image.1 q
  have nativeRequest (q : ℕ) : (Ctx.availability.state (h q).native).request = W₀ := by
    rw [below q]
    exact native.request (index q)
  have fit₀ : ControlFit R W₀ := requests 0 ▸ nativeRequest 0 ▸ (h 0).fit
  have joins₀ : W₀.retainedJoins = R.retainedJoins := requests 0 ▸ nativeRequest 0 ▸ (h 0).joins
  have nativeTest (q : ℕ) : HEq ((Ctx.availability.state (h q).native).family.test ()) (native.family.test (index q)) := by
    rw [below q]
    exact native.tests (index q)
  have read (q : ℕ) := (h q).origin.read (T := old.family.test q) (requests q) (old.tests q) (nativeRequest q) (nativeTest q)
  have marks (q : ℕ) : (old.evaluation q).lift = (native.evaluation (index q)).lift := by
    have first : ((h q).state.evaluation ()).lift = (old.evaluation q).lift := old.lifts q
    have second : ((Ctx.availability.state (h q).native).evaluation ()).lift = (native.evaluation (index q)).lift := by
      rw [below q]
      exact native.lifts (index q)
    exact first.symm.trans ((h q).origin.lifts.trans second)
  -- the later answer
  obtain ⟨a, paid, extension, joins, fits⟩ := P.later (h 0).answer Q ((requests 0).symm ▸ later)
  rw [requests 0] at extension fits
  obtain ⟨large, fitted⟩ := fits fit
  let W := P.working a
  -- the later family of the context
  let cap (j : Fin m) : ℝ := if j ∈ R.retainedJoins then W₀.maximumJoinEpsilon j else old.controls.epsilon j / 2
  have positive (j : Fin m) : 0 < cap j := by
    dsimp only [cap]
    split
    · exact W₀.maximumJoinEpsilon_positive j
    · exact half_pos (old.controls.epsilon_positive j)
  let demand := controlDemand W₀ W W₀.ordinary cap positive
  have nativeLater : LaterRequestExtension W₀ demand :=
    controlDemand_later fit₀ joins₀ W extension W₀.ordinary Set.Subset.rfl Set.Subset.rfl cap positive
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
  obtain ⟨A, flags, rooms, taylorA, readA, keptA, collarsA⟩ := prepareLaterNativeFamily_at_bounded_anchors old.family
    (testsAtControls W E rangeE) (testsAtControls_angular rangeE angular) (fun i => flagAtControls W (rangeE i) (seed i))
    fitE.refines ((controlDemand_paysTaylor W₀ W W₀.ordinary cap positive).trans refines.2.2.2.2.2.2.2.2.1) delay
    tests.anchors tests.path tests.angles (fun i sign j held u past _ => tests.contours i sign j held u past)
  let outSeed (i : ℕ) : PacketFlagEvaluation Out (A.test i) := S.same.flag (flags i)
  have pathA (i : ℕ) : SamePacketPath (N.family.test i) (A.test i) := concatenatePath (kept i).1 (keptA i).1
  have anchorA (i : ℕ) : (N.family.test i).workingAnchor ≤ (A.test i).workingAnchor := (kept i).2.1.trans (keptA i).2.1
  have readN : RoomComparisonReadback N.family A := readE.trans (RoomComparisonReadback.trans
    (B := testsAtControls W E rangeE) ⟨rfl, fun _ _ _ => Set.Subset.rfl, fun _ _ _ _ _ => rfl, fun _ => le_rfl⟩ readA)
  have held : Ctx.carrier.Carries A := S.carried.carries_family N.history N.request N.tests id pathA (fun i => by
    rw [(N.family.test (id i)).geometry_backstep, (A.test i).geometry_backstep]
    exact sub_le_sub (anchorA i) fitE.backstep) readN.side_power taylorA
  obtain ⟨O, family, _, grows, far, common, targets, _⟩ := P.reply a ℕ A rooms held outSeed
  have startA (i : ℕ) : (E.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    rw [(E.test i).geometry_backstep, (A.test i).geometry_backstep]
    exact sub_le_sub (keptA i).2.1 fitE.backstep
  obtain ⟨history, projected, states⟩ := analyticHistories_onNativeReply N.family N.history N.request N.tests
    fitE.backstep A outSeed pathA anchorA
    (fun i => (keptA i).2.2.2.2.2.1.trans ((kept i).2.2.1.trans (N.lifts i).symm))
    (fun i => (keptA i).2.2.2.2.2.2.1.trans (kept i).2.2.2.1)
    (fun i sign j u past => (congrFun ((keptA i).2.2.2.2.2.2.2 sign j) u).trans
      ((kept i).2.2.2.2 sign j u ((startA i).trans_lt past))) O (O.keepsJoins_of_family_eq family) grows
  have stored (i : ℕ) : ∃ history : S.supply.History, S.base history = next.history (index i) ∧
      S.supply.state history = ⟨W, O.family.reindex (fun _ => i), fun _ => O.evaluation i, O.bounds.reindex (fun _ => i)⟩ := by
    have linked : (Ctx.availability.state (history i).native).request = B := by
      rw [projected i]
      exact N.request i
    obtain ⟨saved, state, below⟩ := answeredHistory_of_native (history i) a (congrArg PacketPathState.request (states i))
      (by rw [linked]; exact fitE) (by rw [linked]; exact nativeJoins)
    exact ⟨saved, below.trans (projected i), state.trans (states i)⟩
  choose saved projects exact using stored
  obtain ⟨reply, replyFamily, evaluation, _, _, growthAt, replyCertificate⟩ :=
    certifiedFamily_of_selected_reply_onCofinal next nextCertified index cofinal A rooms fitE.backstep paid.refines
      pathA anchorA (fun e here => ⟨e, readN.threshold ▸ here, rfl⟩) (fun e here => ⟨e, readN.threshold.symm ▸ here, rfl⟩)
      O (O.keepsJoins_of_family_eq family) saved S.base projects exact growth grows
  obtain ⟨liftRead, growthRead⟩ := replyLifts replyFamily evaluation
  obtain ⟨forward, replyPhase, expressions, replyClock⟩ := fittedReply_readback readN pathA anchorA fitE.backstep
    N.forward phase (fun e here => by
      obtain ⟨t, member, same⟩ := image.2.2 e here
      obtain ⟨t', member', same'⟩ := names t member
      exact ⟨t', member', same.trans same'⟩) clock O
  have onTests : reply.family = A := replyFamily.trans family
  have pathOld (i : ℕ) : SamePacketPath (old.family.test i) (A.test i) := concatenatePath (tests.path i) (keptA i).1
  refine ⟨W, ⟨{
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
      fun z here _ => collarsA i sign j held here⟩
    exact (congrFun ((keptA i).2.2.2.2.2.2.2 sign j) u).trans (tests.contours i sign j held u
      ((startA i).trans_lt (((A.test i).geometry.common_start sign j).symm.trans_lt past)))
  · rw [onTests]
    exact fun i sign j z here _ => inside i sign j (readA.domains i sign j here)

#print axioms AnsweredSetup.preparedRebases

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {Q requested : PacketRequest m n k b}
  {plan : ∀ R, PlannedPacketRequest Out R} {V : PacketAvailability Out plan}

local notation "rate" => Ctx.uniform_forward_anchors.rateConstant

/-- The state recorder for the literal reply on the selected cofinal family. -/
def PreparedScalarAnswers.RebaseRecording (P : PreparedScalarAnswers Ctx.carrier Out growth) (a : P.Answer)
    (source : SelectedHistoryFamily Ctx.availability rate Q) (index : ℕ → ℕ)
    (B : ControlledPacketTests F b (P.admission a) ℕ) (seed : ∀ q, PacketFlagEvaluation Out (B.test q))
    (base : V.History → Ctx.availability.History) : Prop :=
    let A := P.reading a B
    let flags : ∀ q, PacketFlagEvaluation Out (A.test q) :=
        fun q => weakenFlag (seed q) (refines_replyReference (P.working a) (P.reserve_nonnegative a))
    ∀ O : FlagPacketResponse A flags, O.family = A →
        ∃ history : ℕ → V.History, (∀ q, base (history q) = source.history (index q)) ∧
          ∀ q, V.state (history q) =
            ⟨P.working a, O.family.reindex (fun _ => q), fun _ => O.evaluation q, O.bounds.reindex (fun _ => q)⟩

/-- The recorded states on the literal reply keep the native family's exact
cofinal certificate and the original indices. -/
theorem PreparedScalarAnswers.certifiedRebase (P : PreparedScalarAnswers Ctx.carrier Out growth) (a : P.Answer)
    (source : SelectedHistoryFamily Ctx.availability rate Q)
    (certified : Ctx.uniform_forward_anchors.certified Q source)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (B : ControlledPacketTests F b (P.admission a) ℕ)
    (angular : B.InAngularRooms) (carried : Ctx.carrier.Carries B)
    (backstep : (P.admission a).backstep ≤ Q.backstep) (paid : requested.Refines (P.working a))
    (same : ∀ q, (source.family.test (index q)).SameInputs (B.test q))
    (anchor : ∀ q, (source.family.test (index q)).workingAnchor ≤ (B.test q).workingAnchor)
    (threshold : B.threshold = source.family.threshold)
    (seed : ∀ q, PacketFlagEvaluation Out (B.test q))
    (base : V.History → Ctx.availability.History)
    (record : P.RebaseRecording a source index B seed base) :
    ∃ S : SelectedHistoryFamily V rate (P.working a),
      S.family = P.reading a B ∧ S.Exact ∧ S.StartFloor ∧ S.GrowthAt requested growth ∧
        Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth := by
  let A := P.reading a B
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let flags : ∀ q, PacketFlagEvaluation Out (A.test q) := fun q => weakenFlag (seed q) fit
  have rooms : A.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have shorter : (P.working a).backstep ≤ Q.backstep := fit.2.2.2.2.2.2.2.2.2.2.1.trans backstep
  have readThreshold : A.threshold = source.family.threshold := threshold
  obtain ⟨O, family, _, grows, _, _, _, _⟩ := P.reply a ℕ B angular carried flags
  obtain ⟨history, projected, recorded⟩ := record O family
  obtain ⟨S, output, _, exactStates, floor, growthAt, certificate⟩ :=
    certifiedFamily_of_selected_reply_onCofinal source certified index cofinal A rooms shorter paid
      same anchor (fun e here => ⟨e, readThreshold ▸ here, rfl⟩) (fun e here => ⟨e, readThreshold.symm ▸ here, rfl⟩)
      O (O.keepsJoins_of_family_eq family) history base projected recorded growth grows
  exact ⟨S, output.trans family, exactStates, floor, growthAt, certificate⟩

#print axioms PreparedScalarAnswers.certifiedRebase


/-- Fit the selected cofinal family's native tests to the admission before
the literal reply is recorded. The selected indices are retained in its
certificate. -/
theorem PreparedScalarAnswers.certifiedRebase_at_bounded_anchors
    (P : PreparedScalarAnswers Ctx.carrier Out growth) (a : P.Answer)
    (source : SelectedHistoryFamily Ctx.availability rate Q)
    (certified : Ctx.uniform_forward_anchors.certified Q source)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (carried : CarriedHistories Ctx Ctx.availability)
    {U W : PacketRequest m n k b} (old : ControlledPacketTests F b U ℕ)
    (A : ControlledPacketTests F b W ℕ) (angular : A.InAngularRooms)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i))
    (fit : (P.admission a).Refines W) (order : (P.admission a).taylorOrder ≤ W.jetOrder)
    (backstep : (P.admission a).backstep ≤ Q.backstep) (paid : requested.Refines (P.working a))
    (nativePath : ∀ i, SamePacketPath (source.family.test (index i)) (A.test i))
    (nativeAnchor : ∀ i, (source.family.test (index i)).workingAnchor ≤ (A.test i).workingAnchor)
    (nativeStart : ∀ i, (source.family.test (index i)).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (nativeSide : ∀ i, (A.test i).geometry.sidePower ≤ (source.family.test (index i)).geometry.sidePower)
    (nativeThreshold : A.threshold = source.family.threshold) (delay : ℝ)
    (bounded : ∀ i, (A.test i).workingAnchor ≤ (old.test i).workingAnchor + delay)
    (same : ∀ i, SamePacketPath (old.test i) (A.test i))
    (angles : ∀ i j, j ∈ U.retainedJoins → (A.test i).geometry.epsilon j = (old.test i).geometry.epsilon j)
    (contours : ∀ i sign j, j ∈ U.retainedJoins → ∀ u,
      (A.test i).geometry.commonStart < u → (old.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).good u = ((old.test i).geometry.room sign j).good u) :
    ∃ (B : ControlledPacketTests F b (P.admission a) ℕ) (flags : ∀ i, PacketFlagEvaluation Out (B.test i)),
      RoomComparisonReadback A B ∧ (∀ i, (flags i).lift = (seed i).lift) ∧
      ∀ (base : V.History → Ctx.availability.History), P.RebaseRecording a source index B flags base →
        ∃ S : SelectedHistoryFamily V rate (P.working a),
          S.family = P.reading a B ∧ S.Exact ∧ S.StartFloor ∧ S.GrowthAt requested growth ∧
            Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth := by
  obtain ⟨B, flags, rooms, taylor, read, kept, _⟩ :=
    prepareLaterNativeFamily_at_bounded_anchors old A angular seed fit order delay bounded same angles contours
  have path (i : ℕ) : SamePacketPath (source.family.test (index i)) (B.test i) :=
    concatenatePath (nativePath i) (kept i).1
  have anchor (i : ℕ) : (source.family.test (index i)).workingAnchor ≤ (B.test i).workingAnchor :=
    (nativeAnchor i).trans (kept i).2.1
  have start (i : ℕ) : (source.family.test (index i)).geometry.commonStart ≤ (B.test i).geometry.commonStart := by
    refine (nativeStart i).trans ?_
    rw [(A.test i).geometry_backstep, (B.test i).geometry_backstep]
    exact sub_le_sub (kept i).2.1 fit.2.2.2.2.2.2.2.2.2.2.1
  have held := carried.carries_family source.history source.request source.tests index path start
    (fun i => (read.side_power i).trans (nativeSide i)) taylor
  refine ⟨B, flags, read, fun i => (kept i).2.2.2.2.2.1, fun base record => ?_⟩
  exact P.certifiedRebase a source certified index cofinal B rooms held backstep paid path anchor
    (read.threshold.trans nativeThreshold) flags base record

#print axioms PreparedScalarAnswers.certifiedRebase_at_bounded_anchors

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
