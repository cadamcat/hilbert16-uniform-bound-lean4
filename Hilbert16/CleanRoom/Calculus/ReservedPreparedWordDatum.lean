import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ContinuationNewCertification
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedProduction
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRebase
import Hilbert16.CleanRoom.Calculus.ReservedWindowStartTransport
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Separation.SuccessorFamilies
/-! # The prepared word datum on its selected window production -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation JointGrowth JointGrowth.ReserveDraft
open Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

private theorem exists_datum_on_selectedProduction
    (base : PacketData C) {plan : ∀ R, PlannedPacketRequest C R} (planEq : base.plan = plan)
    (A : PacketAvailability C plan) (U : UniformForwardAnchorProduction C plan A)
    (growthEq : U.growthBound = base.uniform_forward_anchors.growthBound)
    (tracked : ∀ (R : PacketRequest m n k b) (A : ControlledPacketTests F b R ℕ),
      (∀ q, PacketEvaluation C (A.test q)) → Prop)
    (certify : ∀ R (B : SelectedHistoryFamily A U.rateConstant R),
      U.certified R B ↔ tracked R B.family B.evaluation)
    (starts : CertifiedFamilyStartRestrictions U)
    (rebase : RebaseWithRoomInclusions A U.rateConstant U.growthBound U.certified True)
    (labels : AvailabilityLabelGrowth A U.growthBound) :
    ∃ D : PacketData C, plan = D.plan ∧ HEq A D.pathSupply ∧
      D.uniform_forward_anchors.rateConstant = U.rateConstant ∧
      D.uniform_forward_anchors.growthBound = U.growthBound ∧
      D.carrier = base.carrier ∧ D.familyReserve = base.familyReserve ∧
      HEq D.familyRooms base.familyRooms ∧
      HEq D.planned_response base.planned_response ∧
      (∀ R (B : ControlledHistoryFamily D R),
        D.uniform_forward_anchors.certified R B ↔ tracked R B.family B.evaluation) ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      ∀ S : RoomComplexPathSupply C base, FullForwardData base →
        ∃ next : RoomComplexPathSupply C D, DatumReceipts D ∧ next.ready = S.ready ∧
          (ForwardContinuation base S → ForwardContinuation D next) ∧
          (PreparedRetainedReplyInputsInClasses base S → PreparedRetainedReplyInputsInClasses D next) := by
  subst plan
  let D := base.withPathProduction U growthEq
  refine ⟨D, rfl, HEq.rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, certify, rebase, fun S full => ?_⟩
  let next := S.withPathProduction U growthEq
  exact ⟨next, ⟨⟨next⟩, starts, CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions rebase,
    labels, full.withPathProduction⟩, rfl, fun forward => forward.withPathProduction,
    fun prepared => prepared.withPathProduction⟩

set_option maxHeartbeats 4500000 in
/-- Assemble the exact prepared frame from the selected planned replies
and the forward production on its own window histories. The continuation
on that datum uses the original readiness and its admitted responses.
The first answer and the datum each keep their prescribed earlier reserve.
Source: `03-separation.tex:91–112,1236–1299`; `04-calculus.tex:42–77,223–241,494–537`. -/
theorem exists_preparedWindowWordFrame_with_continuation_keepsAdmission
    (P : PreparedScalarAnswers V.carrier C growth)
    (shape : ∀ R R', R.SameGrowthShape R' → growth R = growth R')
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (ten : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (base : PacketData C)
    (planEq : base.plan = fun R => (P.cuts (first R)).plan (paid R))
    (growthEq : base.uniform_forward_anchors.growthBound = growth) :
    ∃ frame : PreparedWindowWordFrame C growth, frame.chart = V ∧ frame.near = near ∧ HEq frame.answers P ∧
      (∀ R, frame.answers.reserve (frame.first R) = P.reserve (first R)) ∧
      frame.datum.plan = base.plan ∧ frame.datum.carrier = base.carrier ∧
      frame.datum.familyReserve = base.familyReserve ∧
      HEq frame.datum.familyRooms base.familyRooms ∧ HEq frame.datum.planned_response base.planned_response ∧
      RebaseWithRoomInclusions frame.datum.availability frame.datum.uniform_forward_anchors.rateConstant
        frame.datum.uniform_forward_anchors.growthBound frame.datum.uniform_forward_anchors.certified True ∧
      ∀ S : RoomComplexPathSupply C base, FullForwardData base →
        ∃ next : RoomComplexPathSupply C frame.datum, DatumReceipts frame.datum ∧ next.ready = S.ready ∧
          (ForwardContinuation base S → ForwardContinuation frame.datum next) ∧
          (PreparedRetainedReplyInputsInClasses base S → PreparedRetainedReplyInputsInClasses frame.datum next) := by
  let H := P.windowHistoryStates first paid joins service regime within below
  let U := P.windowForwardProduction shape first paid joins service regime within below window backgrounds
  let cert (R : PacketRequest m n k b) (B : ControlledPacketTests F b R ℕ)
      (E : ∀ q, PacketEvaluation C (B.test q)) : Prop :=
    ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth B E
  have starts := P.windowForwardProduction_starts shape first paid joins service regime within below window backgrounds
  have rebase : RebaseWithRoomInclusions H.availability U.rateConstant U.growthBound U.certified True :=
    P.windowHistories_rebase first paid joins service regime within below window backgrounds
  obtain ⟨D, plan, supply, rate, growthRead, carrier, reserve, rooms, response, certify, rebaseOn, continuation⟩ :=
    exists_datum_on_selectedProduction base planEq H.availability U growthEq.symm cert (fun _ _ => Iff.rfl)
      starts rebase H.availability_growth
  let frame : PreparedWindowWordFrame C growth :=
    { chart := V
      near := near
      service := service
      regime := regime
      answers := P
      first := first
      paid := paid
      joins := joins
      within := within
      below := below
      orderTen := ten
      window := window
      backgrounds := backgrounds
      datum := D
      planEq := plan
      supplyEq := supply
      rateEq := rate
      growthEq := growthRead
      certify := certify }
  exact ⟨frame, rfl, rfl, HEq.rfl, fun _ => rfl, plan.symm.trans planEq.symm, carrier, reserve, rooms, response,
    rebaseOn, continuation⟩

set_option maxHeartbeats 4500000 in
/-- Assemble the exact prepared frame from the selected planned replies
and the forward production on its own window histories. The continuation
on that datum uses the original readiness and its admitted responses.
The first answer keeps its prescribed earlier reserve.
Source: `03-separation.tex:91–112,1236–1299`; `04-calculus.tex:42–77,223–241,494–537`. -/
theorem exists_preparedWindowWordFrame_with_continuation_keepsReserve
    (P : PreparedScalarAnswers V.carrier C growth)
    (shape : ∀ R R', R.SameGrowthShape R' → growth R = growth R')
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (ten : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (base : PacketData C)
    (planEq : base.plan = fun R => (P.cuts (first R)).plan (paid R))
    (growthEq : base.uniform_forward_anchors.growthBound = growth) :
    ∃ frame : PreparedWindowWordFrame C growth, frame.chart = V ∧ HEq frame.answers P ∧
      (∀ R, frame.answers.reserve (frame.first R) = P.reserve (first R)) ∧
      frame.datum.plan = base.plan ∧ frame.datum.carrier = base.carrier ∧
      HEq frame.datum.familyRooms base.familyRooms ∧ HEq frame.datum.planned_response base.planned_response ∧
      RebaseWithRoomInclusions frame.datum.availability frame.datum.uniform_forward_anchors.rateConstant
        frame.datum.uniform_forward_anchors.growthBound frame.datum.uniform_forward_anchors.certified True ∧
      ∀ S : RoomComplexPathSupply C base, FullForwardData base →
        ∃ next : RoomComplexPathSupply C frame.datum, DatumReceipts frame.datum ∧ next.ready = S.ready ∧
          (ForwardContinuation base S → ForwardContinuation frame.datum next) ∧
          (PreparedRetainedReplyInputsInClasses base S → PreparedRetainedReplyInputsInClasses frame.datum next) := by
  obtain ⟨frame, chart, _, answers, reserve, plan, carrier, _, rooms, response, rebase, continuation⟩ :=
    exists_preparedWindowWordFrame_with_continuation_keepsAdmission P shape first paid joins service regime
      within below window backgrounds ten base planEq growthEq
  exact ⟨frame, chart, answers, reserve, plan, carrier, rooms, response, rebase, continuation⟩

set_option maxHeartbeats 4500000 in
/-- The selected word frame and its continuation on the fitted plan. -/
theorem exists_preparedWindowWordFrame_with_continuation
    (P : PreparedScalarAnswers V.carrier C growth)
    (shape : ∀ R R', R.SameGrowthShape R' → growth R = growth R')
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (ten : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (base : PacketData C)
    (planEq : base.plan = fun R => (P.cuts (first R)).plan (paid R))
    (growthEq : base.uniform_forward_anchors.growthBound = growth) :
    ∃ frame : PreparedWindowWordFrame C growth, frame.chart = V ∧ HEq frame.answers P ∧
      frame.datum.plan = base.plan ∧ frame.datum.carrier = base.carrier ∧
      HEq frame.datum.familyRooms base.familyRooms ∧ HEq frame.datum.planned_response base.planned_response ∧
      RebaseWithRoomInclusions frame.datum.availability frame.datum.uniform_forward_anchors.rateConstant
        frame.datum.uniform_forward_anchors.growthBound frame.datum.uniform_forward_anchors.certified True ∧
      ∀ S : RoomComplexPathSupply C base, FullForwardData base →
        ∃ next : RoomComplexPathSupply C frame.datum, DatumReceipts frame.datum ∧ next.ready = S.ready ∧
          (ForwardContinuation base S → ForwardContinuation frame.datum next) ∧
          (PreparedRetainedReplyInputsInClasses base S → PreparedRetainedReplyInputsInClasses frame.datum next) := by
  obtain ⟨frame, chart, answers, _, plan, carrier, rooms, response, rebase, continuation⟩ :=
    exists_preparedWindowWordFrame_with_continuation_keepsReserve P shape first paid joins service regime
      within below window backgrounds ten base planEq growthEq
  exact ⟨frame, chart, answers, plan, carrier, rooms, response, rebase, continuation⟩

set_option maxHeartbeats 4500000 in
/-- The selected word frame keeps the actual planned replies of its input datum. -/
theorem exists_preparedWindowWordFrame_keeps_plannedReplies
    (P : PreparedScalarAnswers V.carrier C growth)
    (shape : ∀ R R', R.SameGrowthShape R' → growth R = growth R')
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (ten : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (base : PacketData C)
    (planEq : base.plan = fun R => (P.cuts (first R)).plan (paid R))
    (growthEq : base.uniform_forward_anchors.growthBound = growth) :
    ∃ frame : PreparedWindowWordFrame C growth, frame.chart = V ∧ HEq frame.answers P ∧
      frame.datum.plan = base.plan ∧ frame.datum.carrier = base.carrier ∧
      HEq frame.datum.familyRooms base.familyRooms ∧ HEq frame.datum.planned_response base.planned_response := by
  obtain ⟨frame, chart, answers, plan, carrier, rooms, response, _, _⟩ :=
    exists_preparedWindowWordFrame_with_continuation P shape first paid joins service regime within below
      window backgrounds ten base planEq growthEq
  exact ⟨frame, chart, answers, plan, carrier, rooms, response⟩

/-- The selected word frame with its prepared scalar answers. -/
theorem exists_preparedWindowWordFrame_on_datum
    (P : PreparedScalarAnswers V.carrier C growth)
    (shape : ∀ R R', R.SameGrowthShape R' → growth R = growth R')
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (ten : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (base : PacketData C)
    (planEq : base.plan = fun R => (P.cuts (first R)).plan (paid R))
    (growthEq : base.uniform_forward_anchors.growthBound = growth) :
    ∃ frame : PreparedWindowWordFrame C growth, frame.chart = V ∧ HEq frame.answers P := by
  obtain ⟨frame, chart, answers, _⟩ :=
    exists_preparedWindowWordFrame_keeps_plannedReplies P shape first paid joins service regime within below
      window backgrounds ten base planEq growthEq
  exact ⟨frame, chart, answers⟩

#print axioms exists_preparedWindowWordFrame_with_continuation_keepsAdmission
#print axioms exists_preparedWindowWordFrame_with_continuation_keepsReserve
#print axioms exists_preparedWindowWordFrame_with_continuation
#print axioms exists_preparedWindowWordFrame_keeps_plannedReplies
#print axioms exists_preparedWindowWordFrame_on_datum

end Hilbert16.CleanRoom.Cleanup
