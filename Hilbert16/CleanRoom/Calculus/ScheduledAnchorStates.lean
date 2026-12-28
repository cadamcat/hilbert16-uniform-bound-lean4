import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # Bounded histories on a scheduled answer

Each state keeps its occurrence, its native path and its ordinary
room. The anchor production uses the selected scalar plan at its
actual reserve, with the same side bound for every member.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out K : PacketCore Tag F n b} {carrier : FamilyCarrier K}
  {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ} {growth : PacketRequest m n k b → ℝ}
  {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth}

/-- The selected native request needs the same contour caps only at
joins already in use. The next finite request can raise its orders,
minimum side weight and backstep independently.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537`. -/
def HeldAngleFit (R W : PacketRequest m n k b) : Prop :=
  ∀ j ∈ R.retainedJoins, W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j

theorem HeldAngleFit.of_controls {R W : PacketRequest m n k b} (paid : ControlFit R W) : HeldAngleFit R W :=
  fun j _ => paid.angle j

theorem HeldAngleFit.later {R N : PacketRequest m n k b} (fit : HeldAngleFit R N)
    (joins : N.retainedJoins = R.retainedJoins) (Q : PacketRequest m n k b)
    (advance : LaterRequestExtension R Q) (O : OrdinaryRoom n b)
    (small : O.smaller ⊆ N.ordinary.smaller) (large : O.larger ⊆ N.ordinary.larger)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (held : ∀ j ∈ R.retainedJoins, N.maximumJoinEpsilon j ≤ cap j) :
    LaterRequestExtension N (controlDemand N Q O cap positive) := by
  refine ⟨⟨subset_rfl, joins ▸ advance.1.2.1, subset_rfl, fun _ h => h, le_max_left _ _,
    fun _ => (min_le_left _ _).trans (min_le_left _ _), fun _ h => h, subset_rfl, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, small, large, fun _ h => h⟩, ?_, fun _ h => h, le_rfl, le_rfl, fun _ h fresh => (fresh h).elim,
    fun _ h _ => h⟩
  intro j hj
  have old : j ∈ R.retainedJoins := joins ▸ hj
  exact le_min (le_min le_rfl ((fit j old).trans (advance.2.1 j old))) (held j old)

#print axioms HeldAngleFit.later

/-- The member and its native history carry the same contours and
marks. Both the room and the side power are paid on the native chart. -/
structure ScheduledNativeState (ctx : PacketData C) (P : ScheduledScalarData carrier Out growth)
    extends AnalyticNativeHistory (K := Out) ctx growth where
  answer : P.Answer
  working : state.request = P.working answer
  fit : HeldAngleFit state.request (ctx.availability.state native).request
  joins : (ctx.availability.state native).request.retainedJoins = state.request.retainedJoins
  power : (state.family.test ()).geometry.sidePower ≤ ((ctx.availability.state native).family.test ()).geometry.sidePower
  ordinary : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ state.request.ordinary.larger → t ∈ C.ordinaryDomain

/-- Conditions for transporting all initial plans along the one chart. -/
structure ScheduledNativePlan (ctx : PacketData C) (P : ScheduledScalarData carrier Out growth)
    (near : Set (ComplexSpace n)) extends ScheduledAnchorPlan P near where
  same : SameFrame C Out
  carried : CarriedHistories ctx ctx.availability
  room : ctx.carrier.room = carrier.room
  background : ctx.carrier.background = carrier.background
  power : ctx.carrier.sidePower = carrier.sidePower
  rebox : ∀ a (O : OrdinaryRoom n b), O.smaller ⊆ (P.working a).ordinary.smaller →
    O.larger ⊆ (P.working a).ordinary.larger →
    ∃ a', P.working a' = (P.working a).withRoom O ∧ P.reserve a' = P.reserve a

namespace ScheduledNativePlan

variable (B : ScheduledNativePlan ctx P near)

abbrev fitted := B.plan ctx

theorem replies : CarriedReservedWorkingReplies ctx.carrier B.fitted B.reserve B.reserve_nonnegative growth :=
  B.nativeReplies ctx B.room B.background B.power

theorem atPlan (R : PacketRequest m n k b) :
    ∃ a, P.working a = (B.fitted R).working ∧ P.reserve a = B.reserve R := by
  have fit := (planOnReservedNativeAnchorRoom_controls (B.firstPlan R) ctx (B.reserve R) (B.reserve_nonnegative R)).1
  exact B.rebox (B.first R) (B.fitted R).working.ordinary fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.exceptAngles.larger

/-- Register a native state under the very answer of its fitted plan. -/
theorem stored (R : PacketRequest m n k b) (h : AnalyticNativeHistory (K := Out) ctx growth)
    (request : h.state.request = (B.fitted R).working)
    (native : (ctx.availability.state h.native).request = (ctx.plan (B.native R)).working)
    (side : (h.state.family.test ()).geometry.sidePower ≤
      ((ctx.availability.state h.native).family.test ()).geometry.sidePower) :
    ∃ s : ScheduledNativeState ctx P, s.state = h.state ∧ s.native = h.native := by
  obtain ⟨a, working, _⟩ := B.atPlan R
  have fit := (planOnReservedNativeAnchorRoom_controls (B.firstPlan R) ctx (B.reserve R) (B.reserve_nonnegative R)).2.1
  refine ⟨⟨h, a, request.trans working.symm, ?_, ?_, side, ?_⟩, rfl, rfl⟩
  · rw [request, native]
    exact HeldAngleFit.of_controls (ControlFit.of_refines ((refines_replyReference (B.fitted R).working (B.reserve_nonnegative R)).trans fit))
  · rw [request, native]
    exact ctx.availability.initial_joins _
  · rw [request]
    exact fun t here => (B.ordinary ctx R t here).1

def targets (R : PacketRequest m n k b) (T : PacketTargets Out (B.fitted R).working) :
    PacketTargets C (B.fitted R).working :=
  B.same.symm.targets T id strictMono_id (fun q => B.same.symm.inside (T.point_admissible q)
    ((B.ordinary ctx R _ ((B.fitted R).working.ordinary.closure_inside (subset_closure (T.ordinary_range q)))).1))
    Set.Subset.rfl

theorem anchors (R : PacketRequest m n k b) (T : PacketTargets Out (B.fitted R).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I : AnalyticProfiledHistories ctx B.fitted growth R T M) (history : ℕ → ScheduledNativeState ctx P),
      (∀ q, (history q).state = polynomialAnchorState I.anchors I.bounds q) ∧
        ∀ q, (history q).native = (I.history q).native := by
  obtain ⟨I, native⟩ := profiledReservedHistoriesOnNativeRoom_with_sidePower ctx B.carried B.firstPlan growth B.reserve
    B.reserve_nonnegative B.replies R T (B.targets R T) rfl rfl rfl (fun E => B.same.flag E) (fun _ => rfl)
    (fun _ here => (List.not_mem_nil here).elim) d M affine
  choose history states linked using fun q => B.stored R (I.history q)
    (congrArg PacketPathState.request (I.exact_state q)) (native q).1 (native q).2
  exact ⟨I, history, fun q => (states q).trans (I.exact_state q), linked⟩

end ScheduledNativePlan

#print axioms ScheduledNativePlan.stored
#print axioms ScheduledNativePlan.anchors

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
