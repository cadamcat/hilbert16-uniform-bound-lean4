import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAnalyticHistoriesOnNativeReply
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.CleanRoom.Tools.JointLawAnsweredRebase
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCertifiedReplyFamily
import Hilbert16.CleanRoom.Tools.JointLawCofinalRebaseReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFittedFamilyReanchor
import Hilbert16.CleanRoom.Tools.JointLawFittedReplyReadback
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Fitted rebase of a scheduled family

Only the new scalar request needs a choice of finite items. On the
native family raise the controls while leaving every item unchanged.
The resulting histories project to the same cofinal indices, and
the reply retains the old path, labels, marks, and joins.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1354`;
`04-calculus.tex:34–77,95–158,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open private replyLifts from Hilbert16.CleanRoom.Tools.JointLawAnsweredRebase
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out K : PacketCore Tag F n b} {carrier : FamilyCarrier K}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {Ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth}

set_option maxHeartbeats 8000000 in
theorem ScheduledNativePlan.guardedRebase (S : ScheduledNativePlan Ctx P near)
    {availability : PacketAvailability Out S.fitted}
    (readHistory : availability.History → ScheduledNativeState Ctx P)
    (stateRead : ∀ h, availability.state h = (readHistory h).state)
    (register : ∀ h : ScheduledNativeState Ctx P,
      ∃ saved : availability.History, availability.state saved = h.state ∧ (readHistory saved).native = h.native)
    (service : P.GuardedLater)
    (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors) :
    PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := Ctx) growth (V := availability)
      (fun h => (readHistory h).native) := by
  intro R old certificate Q later heldItems range fit backgroundFit
  obtain ⟨⟨W₀, native, index, cofinal, image, certified⟩, _⟩ := certificate
  let h (q : ℕ) : ScheduledNativeState Ctx P := readHistory (old.history q)
  have requests (q : ℕ) : (h q).state.request = R :=
    (congrArg PacketPathState.request (stateRead (old.history q))).symm.trans (old.request q)
  have readTests (q : ℕ) : HEq ((h q).state.family.test ()) (old.family.test q) := by
    change HEq (((readHistory (old.history q)).state.family.test ())) (old.family.test q)
    rw [← stateRead (old.history q)]
    exact old.tests q
  have below (q : ℕ) : (h q).native = native.history (index q) := image.1 q
  have nativeRequest (q : ℕ) : (Ctx.availability.state (h q).native).request = W₀ := by
    rw [below q]
    exact native.request (index q)
  have fit₀ : HeldAngleFit R W₀ := requests 0 ▸ nativeRequest 0 ▸ (h 0).fit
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
  have working : P.working (h 0).answer = R := (h 0).working.symm.trans (requests 0)
  obtain ⟨a, paid, extension, joins, fits⟩ :=
    service (h 0).answer Q (working.symm ▸ later) (working.symm ▸ heldItems)
  rw [working] at extension fits
  obtain ⟨large, fitted⟩ := fits fit backgroundFit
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
    fit₀.later joins₀ W extendsAdmission W₀.ordinary Set.Subset.rfl Set.Subset.rfl cap positive
      (fun j held => (if_pos held).ge)
  have keptNative : HeldDemandsKept W₀ demand := controlDemand_held W₀ W _ _ _
  have bgNative : BackgroundRoomFits C (W₀.withRoom demand.ordinary) demand :=
    controlDemand_background C W₀ W _ _ _
  obtain ⟨B, refines, _, _, nativeJoins, _, shift, nonnegative, _, moved⟩ := rebases.onCofinal native certified index cofinal
    nativeLater keptNative (fun i sign j z inside => ((native.family.test i).room_ordinary_range inside).2)
    (controlDemand_room C W₀ W W₀.ordinary cap positive) bgNative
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
  obtain ⟨O, _, _, family, _, grows, far, common, targets, _⟩ := P.reply a ℕ admitted angular (S.carries held) outSeed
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
    have request : (history i).state.request = P.working a := congrArg PacketPathState.request (states i)
    let selected : ScheduledNativeState Ctx P :=
      ⟨history i, a, request, by rw [request, linked]; exact HeldAngleFit.of_controls fitWorking,
        by rw [request, linked]; exact nativeJoins, power, by
          intro t here
          rw [request] at here
          apply (h 0).ordinary t
          rw [requests 0]
          exact extension.1.exceptAngles.larger here⟩
    obtain ⟨saved, state, below⟩ := register selected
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

#print axioms ScheduledNativePlan.guardedRebase

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
