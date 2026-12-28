import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularOwnAnswerReceipt
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ForwardAnswersRead
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedReplyClassRooms
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Calculus.PreparedWindowCertify
import Hilbert16.CleanRoom.Calculus.PreparedWindowDatum
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.PreparedWindowInside
import Hilbert16.CleanRoom.Calculus.PreparedWindowListedAngular
import Hilbert16.CleanRoom.Calculus.PreparedWindowReadyContinuation
import Hilbert16.CleanRoom.Calculus.PreparedWindowRebase
import Hilbert16.CleanRoom.Calculus.PreparedWindowStarts
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFixedWindowWords
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessFrame
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReadyFrame
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledShortFirst
import Hilbert16.CleanRoom.Calculus.ScheduledWindowMember
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawTrackedLiftFirst
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The marked read of a positive member on a common ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.Route OwnAnswers

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {order : ℕ} {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 8500000 in
/-- The selected working plans, the bounded lifts and the schedules at
the marks use one datum, with the original list's growth function. Each
derivative word is served on the common ordinary room and its own cuts.
Source: `03-separation.tex:91–172,1211–1255,1335–1354`;
`04-calculus.tex:42–77,223–241,407–432,494–605,662–673`. -/
theorem FiniteListLaw.markedRead_of_commonRoom (law : FiniteListLaw V near order Y)
    (answers : ListAnswers V Y G) (shapes : ∀ i R Q, R.SameGrowthShape Q → G i R = G i Q)
    (short : answers.ShortWindows) (service : RoomService V near) (one : OneCeilingRooms V near)
    (regime : PacketRegimeWitness C)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ),
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgroundJets : WindowBackgroundsIn V.chart near V.order)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive) :
    ∃ (D : PacketData (Y e).core) (S : RoomComplexPathSupply (Y e).core D),
      FrameDatum (V.toMember (Y e) (law.inside e)) D ∧ D.coherenceOrder = order ∧
      D.uniform_forward_anchors.growthBound = G e ∧ PreparedMarkedRead V D S ∧
      (∀ R, PaysFiniteRequest R (D.plan R).working) ∧
      (∀ R, ∃ a : answers.Answer, answers.On a univ ∧
        ∀ i, (answers.working a).member i = (D.plan R).working) ∧
      ScheduledPlanClasses D ∧ ScheduledHalfInputs S ∧ D.uniform_forward_anchors.rateConstant = 2 ∧
      ((ReserveDraft.ListAnswers.withPreparedReply answers).answerData.memberScalar shapes law.inside e).JoinlessSources D ∧
      (∀ R, (D.plan R).working.safeIntervalLength ≤ 1) ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), GrowthFixedByWords D S (retainedChain hm (Y e).core D positive) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  obtain ⟨memberRegime⟩ := (sameFrame_of_atom (Y e)).regime_exists regime
  let U := V.toMember (Y e) (law.inside e)
  let room := service.toMember (Y e) (law.inside e)
  have oneU : OneCeilingRooms U near := one
  have backgrounds (i : Fin m) : TerminalMarksFree ((Y e).core.backgroundAtlas i) := by
    rw [(Y e).backgroundAtlas_frame]
    exact law.background_marks i
  have atMarks : ReadsAtMarks U.carrier U.mark (Y e).core :=
    ReadsAtMarks.toMember (law.reads.2 e) (Y e) (law.inside e)
  let B := (ReserveDraft.ListAnswers.withPreparedReply answers).answerData.memberScalar shapes law.inside e
  obtain ⟨base, inside₀, below, orders₀, bounds₀, agree₀, classes₀, available, chosen₀⟩ :=
    (answers.toMember (Y e) (law.inside e)).ownAnswers_exist_oneWithReceiptAndPlans shapes e rfl
      room.neighbourhood.opened room.neighbourhood.contains room.ceiling room.ceiling_positive
      (room.ceiling_eq oneU)
      (fun _ A => ∀ a : B.Answer, (∀ j, (B.working a).maximumJoinEpsilon j ≤ room.ceiling 0 j) →
        ∃ x, A.working x = B.working a)
      (fun a low => ⟨⟨a.1, low⟩, rfl⟩)
  let P := base.shortFirst
  have inside (R) : (P.answers.working (P.first R)).ordinary.larger ⊆ near :=
    inside₀ (ReserveDraft.shortColumnRequest R)
  have orders (R) : 10 ≤ (P.answers.working (P.first R)).taylorOrder :=
    orders₀ (ReserveDraft.shortColumnRequest R)
  have classes : P.ClassOrders room.ceiling := base.shortFirst_classes classes₀
  obtain ⟨T, fixed, fits, same⟩ := base.shortFirst_classes classes₀
  have bounds (R : PacketRequest m n k b) : ∃ t : ℕ, ∀ Q, R.SameBeforeCeiling Q →
      (P.answers.working (P.first Q)).jetOrder ≤ t ∧ (P.answers.working (P.first Q)).taylorOrder ≤ t := by
    refine ⟨T R, fun Q h => ?_⟩
    rw [← fixed R Q h]
    exact ⟨(fits Q).1, (fits Q).2.1⟩
  have agree (R : PacketRequest m n k b) : ∃ W₀ : PacketRequest m n k b, ∀ Q, R.SameBeforeCeiling Q →
      W₀.SameBeforeCeiling (P.answers.working (P.first Q)) := ⟨_, same R⟩
  have chosen (R) : ∃ a : answers.Answer, answers.On a univ ∧
      ∀ i, (answers.working a).member i = (P.plan R).working := chosen₀ (ReserveDraft.shortColumnRequest R)
  have within : P.FirstRoomsIn room := ⟨inside, below⟩
  have coherence := law.coherent e P.plan
  let old := P.trackedHistories room memberRegime within
  have laterOld : old.LaterFamilies := trackedHistories_later
  have targets : old.TargetFamilies := trackedHistories_targets
  have probesOld : old.ProbesAndAims := trackedHistories_probesAndAims
  let H := P.windowTrackedHistories room memberRegime within
  have later : H.LaterFamilies := windowHistories_later window backgroundJets
  have probes : H.ProbesAndAims := windowHistories_probesAndAims
  let D := H.datum memberRegime later targets probes order coherence
  obtain ⟨S, marked, replies, prepared, ready⟩ := windowHistories_nativeReadyContinuation
    (P := P) (service := room) (regime := memberRegime) (within := within)
    later targets probes laterOld probesOld order coherence classes orders atMarks (law.marks e) backgrounds positive
  have continues : ContinuesAtMarks U D := ⟨windowHistories_starts later targets probes,
    S, marked, fun _ => prepared.toClasses.toRoom.toByClass.below, replies⟩
  have frame := H.frameDatum memberRegime later targets probes order coherence continues
    trackedHistories_carriedTargets bounds agree
  have listed : PreparedListedDatumOn V D :=
    law.listedOnFirstAnswers answers shapes short e D rfl rfl P.paid chosen
  have carried : CarriedOn D V.chart V.power := ⟨rfl, rfl, rfl⟩
  let M : SelectedPreparedMember V (Y e).core :=
    ⟨v, Y, e, rfl, G, shapes, (LaterWordsDraft.ListAnswers.withPreparedReply (fun _ _ => True) answers).toCanonical⟩
  have read : PreparedMarkedRead V D S :=
    ⟨listed, carried.onPlans, fun _ _ _ h => carried.carries h, frame.receipts, replies.continuation, prepared,
      marked, fun hm => PreparedMarkedNativeSchedules.of_commonRoom hm M (law.inside e) le_rfl order
        (law.coherent e) service window backgroundJets⟩
  have lifts (R) : WindowTrackedLiftThrough P (P.answers.working (P.first R)).ordinary.larger (P.first R) := by
    let a := P.first R
    let W := P.answers.working a
    obtain ⟨T, jet, taylor, low⟩ := within.2 a
    obtain ⟨_, _, _, lead0, serve⟩ := window T W jet taylor low
    obtain ⟨_, localRoom⟩ := serve W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)
    exact windowTrackedLiftThrough_of_localFrameService P a memberRegime localRoom lead0 backgroundJets (within.1 R)
      room.neighbourhood (orders R)
  exact ⟨D, S, frame, rfl, rfl, read, P.paid, chosen,
    scheduledPlanClasses room classes rfl (fun _ => rfl),
    scheduledHalfInputs room memberRegime within laterOld targets probesOld order coherence classes orders
      atMarks (law.marks e) backgrounds S ready, rfl,
    P.joinlessSources room memberRegime within later targets probes order coherence B available, base.shortFirst_width, later,
    certifiedThrough_windowHistories_slow later targets probes order coherence
      (trackedLiftThrough_first P room memberRegime within orders),
    certifiedBoundedThrough_of_localLifts within later targets probes order coherence lifts,
    fun hm symbols minimum => insideCoreMark_of_windowHistoriesWith (minimum := minimum) later targets probes
      order coherence window backgroundJets lifts hm S (fun _ => symbols)⟩

#print axioms FiniteListLaw.markedRead_of_commonRoom

end Hilbert16.CleanRoom.JointGrowth
