import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawJointOrdinaryRoom
import Hilbert16.CleanRoom.Tools.JointLawOfListLaw
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.RequestRooms.AngularRooms
/-! # Joint responses of guarded prepared answers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (PreparedJointLaw replyReferenceRequest refines_replyReference)

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {ι : Type}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- On one admitted family, equal member requests make the literal list reply
into a joint response of the selected list. -/
theorem PreparedListAnswers.joint (S : PreparedListAnswers V L G LaterAsk) (e₀ : Fin v)
    {a : S.Answer} (on : S.On a univ) {W : PacketRequest m n k b}
    (same : ∀ e, (S.working a).member e = W) {R : PacketRequest m n k b} (asks : R.Refines W)
    (B : ControlledPacketTests F b (S.admission a) ι)
    (angular : B.InAngularRooms) (carried : V.carrier.Carries B) :
    let A := B.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems W).test i))
      (lifts : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j),
      ∃ far : RateThreshold m, CommonFar (A.withItems W) far ∧ JointResponse (A.withItems W) L seed far R G := by
  dsimp only
  intro seed lifts
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by have := e₀.isLt; omega⟩
  obtain rfl := same e₀
  let controls := (S.working a).controls
  let X := (S.working a).member e₀
  let A := B.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl
  have replies : RepliesAt controls (S.working a).items A L G fun _ => (S.good a).sets 1 :=
    ⟨_, fun flags marks => S.reply a (id : Fin (u + 1) → Fin (u + 1))
      (S.on_subset a _ _ (subset_univ _) on) ι B angular carried flags marks 1 one_pos⟩
  have common := replies.with_controls
  rw [show (fun e => controls.withItems ((S.working a).items e)) = fun _ => X from funext same] at common
  obtain ⟨cuts, reply⟩ := common
  exact (reply seed (fun e e' i => funext fun sign => funext fun j => lifts e e' i sign j)).joint asks

#print axioms PreparedListAnswers.joint


/-- The selected common answer reads the literal cut of its admitted
family in a smaller ordinary room. -/
theorem PreparedListAnswers.joint_in_room (S : PreparedListAnswers V L G LaterAsk)
    (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e₀ : Fin v)
    {a : S.Answer} (on : S.On a univ) {W : PacketRequest m n k b}
    (same : ∀ e, (S.working a).member e = W) {O : OrdinaryRoom n b}
    (large : O.larger ⊆ W.ordinary.larger) {R : PacketRequest m n k b} (asks : R.Refines W)
    (B : ControlledPacketTests F b (replyReferenceRequest (W.withRoom O) (S.reserve a) (S.reserve_nonnegative a)) ι)
    (angular : B.InAngularRooms) (carried : V.carrier.Carries B) :
    let A := B.weaken (refines_replyReference (W.withRoom O) (S.reserve_nonnegative a)) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L e).core (A.test i))
      (lifts : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j),
      ∃ far : RateThreshold m, CommonFar A far ∧ JointResponse A L seed far R G := by
  dsimp only
  intro seed lifts
  obtain rfl := same e₀
  let controls := (S.working a).controls
  let X := (S.working a).member e₀
  let A := B.weaken (refines_replyReference (X.withRoom O) (S.reserve_nonnegative a)) rfl
  let range := PacketFamilyOrdinaryRange.of_box_subset B controls.ordinary large
  let full := packetFamilyOnOrdinaryRoom B controls.ordinary range
  let wide : ControlledPacketTests F b (S.admission a) ι := full.withItems controls
  have wideAngular : wide.InAngularRooms := angular
  have wideCarried : V.carrier.Carries wide :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  let readWide := (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl).withItems X
  let flags : ∀ e i, PacketFlagEvaluation (L e).core (readWide.test i) := fun e i => { seed e i with }
  obtain ⟨far, common, response⟩ := S.joint e₀ on same asks wide wideAngular wideCarried flags lifts
  have back : PacketFamilyOrdinaryRange readWide O :=
    PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact ⟨far, common, response.onOrdinaryRoom shapes back e₀⟩

#print axioms PreparedListAnswers.joint_in_room

/-- Select a common answer by lowering the named join ceilings at the
requested controls. Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,494–537`. -/
theorem PreparedListAnswers.exists_answer (S : PreparedListAnswers V L G LaterAsk)
    (R : PacketRequest m n k b) :
    ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧
      PaysFiniteRequest R W ∧ W.retainedJoins = R.retainedJoins := by
  obtain ⟨ceiling, positive, serveAll⟩ := S.initial R
  obtain ⟨_, _, _, _, _, serve⟩ := serveAll R (PacketRequest.SameItems.refl R)
  obtain ⟨a, W, on, same, later, joins, _⟩ := serve (R.lowerAngles ceiling positive)
    (R.sameBeforeCeiling_lowerAngles ceiling positive) fun j _ => R.lowerAngles_below ceiling positive j
  exact ⟨a, W, on, same, (R.pays_lowerAngles ceiling positive).trans (pays_of_later later), joins⟩

/-- Select a common prepared answer containing the frame plan's controls.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:46–77,223–241,695–713`. -/
theorem PreparedListAnswers.initial_overPlan (S : PreparedListAnswers V L G LaterAsk)
    (context : PacketData C) (R : PacketRequest m n k b) :
    ∃ (a : S.Answer) (W : PacketRequest m n k b), S.On a univ ∧
      (∀ e, (S.working a).member e = W) ∧ PaysFiniteRequest R W ∧
      W.retainedJoins = R.retainedJoins ∧
      (context.plan R).working.Refines (W.withItems (context.plan R).working) := by
  obtain ⟨a, W, on, same, paid, joins⟩ := S.exists_answer ((context.plan R).working.withItems R)
  have fit : R.Refines ((context.plan R).working.withItems R) :=
    refines_withItems_self (S := (context.plan R).working) (context.plan R).refines
  have pays : PaysFiniteRequest R ((context.plan R).working.withItems R) :=
    ⟨fit, (context.plan R).buffer_requests, (context.plan R).safe_interval, (context.plan R).collar_window⟩
  refine ⟨a, W, on, same, pays.trans paid, joins.trans (context.availability.initial_joins R), ?_⟩
  obtain ⟨_, joined, _, _, side, epsilon, _, _, jet, taylor, backstep, small, large, _⟩ := paid.refines
  exact ⟨Subset.rfl, joined, Subset.rfl, fun _ h => h, side, epsilon, fun _ h => h, Subset.rfl, jet, taylor, backstep,
    small, large, fun _ h => h⟩

/-- The common answer and ordinary room chosen for the datum plans of one request. -/
structure PreparedListJointPlan (S : PreparedListAnswers V L G LaterAsk) (D : ∀ e, PacketData (L e).core)
    (R : PacketRequest m n k b) where
  answer : S.Answer
  common : PacketRequest m n k b
  room : OrdinaryRoom n b
  on : S.On answer univ
  same : ∀ e, (S.working answer).member e = common
  small : room.smaller ⊆ common.ordinary.smaller
  large : room.larger ⊆ common.ordinary.larger
  pays : PaysFiniteRequest R common
  datum_working : ∀ e, ((D e).plan R).working = common.withRoom room

namespace PreparedListJointPlan

variable {S : PreparedListAnswers V L G LaterAsk} {D : ∀ e, PacketData (L e).core}
  {R : PacketRequest m n k b}

abbrev working (P : PreparedListJointPlan S D R) : PacketRequest m n k b := P.common.withRoom P.room

theorem datum_fit (P : PreparedListJointPlan S D R) (e : Fin v) : ((D e).plan R).working.Refines P.working := by
  rw [P.datum_working e]
  exact PacketRequest.refines_refl _

end PreparedListJointPlan

/-- Member data and a common answered plan, with chart carriage read at one
selected member. Source: `03-separation.tex:78–112,132–172,1131–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,90–158,223–241,695–817`. -/
def PreparedMemberDatumPlans (S : PreparedListAnswers V L G LaterAsk) (e₀ : Fin v) : Prop :=
  ∃ D : ∀ e, PacketData (L e).core,
    (∀ e, DatumReceipts (D e)) ∧ (∀ e, (D e).uniform_forward_anchors.growthBound = G e) ∧
    (∀ {Q : PacketRequest m n k b} {ι' : Type} (B : ControlledPacketTests F b Q ι'),
      (D e₀).carrier.Carries B → V.carrier.Carries B) ∧
    ∀ R, Nonempty (PreparedListJointPlan S D R)

/-- The selected datum plans yield a joint response on every admitted
earlier family. Its literal working cut and its reply use the same reserve.
Source: `03-separation.tex:78–112,1211–1254`; `04-calculus.tex:42–77,223–241,407–429`. -/
theorem PreparedListAnswers.jointLaw_of_memberDatumPlans (S : PreparedListAnswers V L G LaterAsk)
    (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e₀ : Fin v)
    (datums : PreparedMemberDatumPlans S e₀) : PreparedJointLaw C L := by
  obtain ⟨D, receipts, growth, carrier, plans⟩ := datums
  refine ⟨D, receipts, fun R => ?_⟩
  obtain ⟨P⟩ := plans (normalizeRequest R)
  refine ⟨P.working, fun _ => normalizeRequest R, S.reserve P.answer, S.reserve_nonnegative P.answer,
    P.datum_fit, fun e => congrArg PacketRequest.taylorOrder (P.datum_working e),
    ((normalizeRequest_pays R).trans P.pays).onSmallerRoom P.small P.large,
    fun _ => normalizeRequest_refines R, fun _ => normalizeRequest_normal R, ?_⟩
  intro ι B angular carried
  dsimp only
  intro _covers _rooms seed lifts _cutoffs _cap _taylor
  obtain ⟨far, common, response⟩ := S.joint_in_room shapes e₀ P.on P.same P.large
    ((normalizeRequest_pays R).trans P.pays).refines B angular (carrier B (carried e₀)) seed lifts
  refine ⟨far, common, ?_⟩
  rw [show (fun e => (D e).uniform_forward_anchors.growthBound) = G from funext growth]
  exact response

#print axioms PreparedListAnswers.initial_overPlan
#print axioms PreparedListAnswers.jointLaw_of_memberDatumPlans

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
