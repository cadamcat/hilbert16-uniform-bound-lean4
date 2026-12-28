import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordDatum
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowFittedDatum
import Hilbert16.CleanRoom.Calculus.ReservedWindowFittedSelection
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseSelection
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # The common earlier reserve of a fitted scalar answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 3000000 in
/-- Realize the fitted first answers at the prescribed common earlier
reserve while keeping the exact working plan and the phase word.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,223–241`. -/
theorem PreparedListAnswers.exists_windowScalar_onFittedPlan_withReserveFloor
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (service : RoomService V near) (base : PacketData (L e).core)
    (original : PacketRequest m n k b → (S.scalar shape (X := V.carrier) rfl e).Answer)
    (paid : ∀ R, PaysFiniteRequest R ((S.scalar shape (X := V.carrier) rfl e).working (original R)))
    (small : ∀ R, (base.plan R).working.ordinary.smaller ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.smaller)
    (large : ∀ R, (base.plan R).working.ordinary.larger ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.larger)
    (planEq : ∀ R,
      let P := S.scalar shape (X := V.carrier) rfl e
      let W := P.working (original R)
      let fit := refines_requestWithRoom W.refines_refl W.ordinary (base.plan R).working.ordinary (small R) (large R)
      (base.plan R) = { (P.cuts (original R)).plan (paid R) with
        working := W.withRoom (base.plan R).working.ordinary
        refines := (paid R).refines.trans fit })
    (inside : ∀ R, (base.plan R).working.ordinary.larger ⊆ near)
    (order : ∀ R, 10 ≤ (base.plan R).working.taylorOrder)
    (ceiling : ∀ R j, (base.plan R).working.maximumJoinEpsilon j ≤ service.ceiling 0 j)
    (phase : ∀ R, [] ∈ (base.plan R).working.derivatives)
    (floor : PacketRequest m n k b → ℝ)
    (enough : ∀ R, (S.scalar shape (X := V.carrier) rfl e).reserve (original R) ≤ floor R) :
    ∃ (P : PreparedScalarAnswers V.carrier (L e).core (G e))
      (first : PacketRequest m n k b → P.Answer) (payment : ∀ R, PaysFiniteRequest R (P.working (first R))),
        P = (((S.scalar shape (X := V.carrier) rfl e).below (service.ceiling 0)).withReservedPhaseWord).withReserveFloor ∧
        (∀ R, (base.plan R) = (P.cuts (first R)).plan (payment R)) ∧
        (∀ R, P.reserve (first R) = floor R) ∧
        (∀ R, (P.working (first R)).retainedJoins = R.retainedJoins) ∧
        (∀ R, (P.working (first R)).ordinary.larger ⊆ near) ∧
        (∀ R, 10 ≤ (P.working (first R)).taylorOrder) ∧
        (∀ a, service.Below (P.admission a)) ∧ ∀ a, [] ∈ (P.working a).derivatives := by
  obtain ⟨P, first, payment, same, plans, reserves, joins, within, ten, below, hasPhase⟩ :=
    S.exists_windowScalar_onFittedPlan_keepsAnswers shape e service base original paid small large planEq
      inside order ceiling phase
  refine ⟨P.withReserveFloor, (fun R => ⟨first R, floor R⟩), payment,
    congrArg PreparedScalarAnswers.withReserveFloor same, plans, ?_, joins, within, ten, ?_, ?_⟩
  · intro R
    exact max_eq_right ((reserves R).trans_le (enough R))
  · intro a
    obtain ⟨T, jets, taylor, angles⟩ := below a.1
    exact ⟨T, jets, taylor, angles⟩
  · intro a
    exact hasPhase a.1

#print axioms PreparedListAnswers.exists_windowScalar_onFittedPlan_withReserveFloor

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.CleanRoom.Cleanup
open Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

private theorem assemble_floor_on_selected_core {Q : PacketCore Tag F n b} (core : Q = C) (e : Fin v)
    (P : PreparedScalarAnswers V.carrier Q (G e))
    (shape : ∀ R R', R.SameGrowthShape R' → G e R = G e R')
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
    (base : PacketData Q)
    (planEq : base.plan = fun R => (P.cuts (first R)).plan (paid R))
    (growthEq : base.uniform_forward_anchors.growthBound = G e) :
    ∃ frame : PreparedWindowWordFrame C (G e),
      frame.chart = V ∧ frame.near = near ∧ HEq frame.answers P ∧ (∀ R, frame.answers.reserve (frame.first R) = P.reserve (first R)) ∧
      HEq frame.datum.plan base.plan ∧ HEq frame.datum.carrier base.carrier ∧
      frame.datum.familyReserve = base.familyReserve ∧
      HEq frame.datum.familyRooms base.familyRooms ∧ HEq frame.datum.planned_response base.planned_response ∧
      RebaseWithRoomInclusions frame.datum.availability frame.datum.uniform_forward_anchors.rateConstant
        frame.datum.uniform_forward_anchors.growthBound frame.datum.uniform_forward_anchors.certified True ∧
      ∀ S : RoomComplexPathSupply _ base, FullForwardData base →
        ∃ next : RoomComplexPathSupply C frame.datum, DatumReceipts frame.datum ∧ next.ready = S.ready ∧
          (ForwardContinuation base S → ForwardContinuation frame.datum next) ∧
          (PreparedRetainedReplyInputsInClasses base S → PreparedRetainedReplyInputsInClasses frame.datum next) := by
  subst Q
  obtain ⟨frame, chart, nearEq, answers, reserve, plan, carrier, datumReserve, rooms, replies, rebase, continuation⟩ :=
    exists_preparedWindowWordFrame_with_continuation_keepsAdmission P shape first paid joins service regime within below
      window backgrounds ten base planEq growthEq
  exact ⟨frame, chart, nearEq, answers, reserve, heq_of_eq plan, heq_of_eq carrier, datumReserve, rooms, replies, rebase, continuation⟩

/-- The chosen fitted datum supplies the planned replies of the prepared
word frame at the prescribed common reserve. The chosen occurrence
and its continuation keep the literal working plan. Source: `03-separation.tex:91–112,1236–1299`;
`04-calculus.tex:42–77,223–241,494–537`. -/
theorem PreparedListAnswers.exists_preparedWindowWordFrame_onFittedDatum_withReserveFloor
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v) (core : (L e).core = C)
    (service : RoomService V near) (base : PacketData (L e).core)
    (original : PacketRequest m n k b → (S.scalar shape (X := V.carrier) rfl e).Answer)
    (paid : ∀ R, PaysFiniteRequest R ((S.scalar shape (X := V.carrier) rfl e).working (original R)))
    (small : ∀ R, (base.plan R).working.ordinary.smaller ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.smaller)
    (large : ∀ R, (base.plan R).working.ordinary.larger ⊆
      ((S.scalar shape (X := V.carrier) rfl e).working (original R)).ordinary.larger)
    (planEq : ∀ R,
      let P := S.scalar shape (X := V.carrier) rfl e
      let W := P.working (original R)
      let fit := refines_requestWithRoom W.refines_refl W.ordinary (base.plan R).working.ordinary (small R) (large R)
      (base.plan R) = { (P.cuts (original R)).plan (paid R) with
        working := W.withRoom (base.plan R).working.ordinary
        refines := (paid R).refines.trans fit })
    (inside : ∀ R, (base.plan R).working.ordinary.larger ⊆ near)
    (order : ∀ R, 10 ≤ (base.plan R).working.taylorOrder)
    (ceiling : ∀ R j, (base.plan R).working.maximumJoinEpsilon j ≤ service.ceiling 0 j)
    (phase : ∀ R, [] ∈ (base.plan R).working.derivatives)
    (floor : PacketRequest m n k b → ℝ)
    (enough : ∀ R, (S.scalar shape (X := V.carrier) rfl e).reserve (original R) ≤ floor R)
    (regime : PacketRegimeWitness C)
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (growthEq : base.uniform_forward_anchors.growthBound = G e) :
    ∃ frame : PreparedWindowWordFrame C (G e),
      frame.chart = V ∧ frame.near = near ∧
      HEq frame.answers (((S.scalar shape (X := V.carrier) rfl e).below (service.ceiling 0)).withReservedPhaseWord).withReserveFloor ∧
      (∀ R, frame.answers.reserve (frame.first R) = floor R) ∧
      HEq frame.datum.plan base.plan ∧ HEq frame.datum.carrier base.carrier ∧
      frame.datum.familyReserve = base.familyReserve ∧
      HEq frame.datum.familyRooms base.familyRooms ∧ HEq frame.datum.planned_response base.planned_response ∧
      RebaseWithRoomInclusions frame.datum.availability frame.datum.uniform_forward_anchors.rateConstant
        frame.datum.uniform_forward_anchors.growthBound frame.datum.uniform_forward_anchors.certified True ∧
      ∀ S : RoomComplexPathSupply _ base, FullForwardData base →
        ∃ next : RoomComplexPathSupply C frame.datum, DatumReceipts frame.datum ∧ next.ready = S.ready ∧
          (ForwardContinuation base S → ForwardContinuation frame.datum next) ∧
          (PreparedRetainedReplyInputsInClasses base S → PreparedRetainedReplyInputsInClasses frame.datum next) := by
  obtain ⟨P, first, payment, rfl, plans, reserves, joins, within, ten, below, _⟩ :=
    S.exists_windowScalar_onFittedPlan_withReserveFloor shape e service base original paid small large planEq
      inside order ceiling phase floor enough
  obtain ⟨frame, chart, nearEq, answers, paidReserve, plan, carrier, datumReserve, rooms, replies, rebase, continuation⟩ :=
    assemble_floor_on_selected_core core e _ (shape e) first payment joins service regime within below
      window backgrounds ten base (funext plans) growthEq
  exact ⟨frame, chart, nearEq, answers, fun R => (paidReserve R).trans (reserves R), plan, carrier, datumReserve, rooms, replies,
    rebase, continuation⟩

#print axioms PreparedListAnswers.exists_preparedWindowWordFrame_onFittedDatum_withReserveFloor

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
