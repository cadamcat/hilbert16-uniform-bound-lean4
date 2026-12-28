import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawNativeRoomProfiledHistories
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RequestRooms.AngularRooms
/-! # The plans and the first histories of a scalar with answered requests

Each finite request takes an answer, in the ordinary room of the context's plan for its anchors. The context's
independent anchors, their profiles and their histories then give those of the new scalar.
Source: `02-flags.tex:581–630`; `03-separation.tex:91–112,142–172,1131–1166,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,717–785`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : ScalarAnswers Ctx.carrier Out growth}

/-- Read a history on the answered requests with the context's own history. -/
def AnsweredHistory.toNative (h : AnsweredHistory Ctx.availability P) : AnalyticNativeHistory (K := Out) Ctx growth :=
  ⟨h.state, h.native, h.origin, h.measured⟩

/-- A measured state at an answered request, on a history of the context which pays its controls and has its
joins. -/
theorem answeredHistory_of_native (h : AnalyticNativeHistory (K := Out) Ctx growth) (a : P.Answer)
    (request : h.state.request = P.working a)
    (fit : ControlFit (P.working a) (Ctx.availability.state h.native).request)
    (joins : (Ctx.availability.state h.native).request.retainedJoins = (P.working a).retainedJoins) :
    ∃ stored : AnsweredHistory Ctx.availability P, stored.state = h.state ∧ stored.native = h.native := by
  obtain ⟨⟨r, family, evaluation, bounds⟩, native, origin, measured⟩ := h
  change r = P.working a at request
  subst request
  exact ⟨⟨a, family, evaluation, bounds, native, fit, joins, origin, measured⟩, rfl, rfl⟩

/-- A scalar on the context's frame with answered requests in all smaller ordinary rooms, and one answer chosen
for each finite request. The chart of the context carries its histories.
Source: `02-flags.tex:597–617,659–697`; `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,223–241`. -/
structure AnsweredSetup (Ctx : PacketData C) (P : ScalarAnswers Ctx.carrier Out growth) where
  same : SameFrame C Out
  carried : CarriedHistories Ctx Ctx.availability
  shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q
  rooms : ∀ a (O : OrdinaryRoom n b), O.smaller ⊆ (P.working a).ordinary.smaller →
    O.larger ⊆ (P.working a).ordinary.larger → ∃ a', P.working a' = (P.working a).withRoom O
  first : PacketRequest m n k b → P.Answer
  paid : ∀ R, PaysFiniteRequest R (P.working (first R))
  joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins

namespace AnsweredSetup

variable (S : AnsweredSetup Ctx P)

/-- The plan at the chosen answer. -/
def answerPlan (R : PacketRequest m n k b) : PlannedPacketRequest Out R := (P.cuts (S.first R)).plan (S.paid R)

/-- The plan in the ordinary room of the context's plan for its anchors. -/
def plan (R : PacketRequest m n k b) : PlannedPacketRequest Out R := planOnNativeAnchorRoom (S.answerPlan R) Ctx

theorem plan_joins (R : PacketRequest m n k b) : (S.plan R).working.retainedJoins = R.retainedJoins :=
  (planOnNativeAnchorRoom_controls (S.answerPlan R) Ctx).2.2.2.2.trans (S.joins R)

theorem answerReplies : CarriedWorkingReplies Ctx.carrier S.answerPlan growth := by
  intro R ι A angular carried seed
  obtain ⟨O, family, cuts, grows, far, common, targets, losses⟩ := P.reply (S.first R) ι A angular carried seed
  exact ⟨O, cuts, O.keepsJoins_of_family_eq family, grows, far, common, targets, losses⟩

theorem replies : CarriedWorkingReplies Ctx.carrier S.plan growth :=
  S.answerReplies.onNativeRooms Ctx S.shape

theorem plan_rates (R : PacketRequest m n k b) : PlanRateGap (S.plan R).toQuantitativePacketPlan :=
  fun _ here => (List.not_mem_nil here).elim

/-- The working request of a plan is an answer in a smaller ordinary room. -/
theorem plan_working (R : PacketRequest m n k b) : ∃ O : OrdinaryRoom n b,
    O.smaller ⊆ (P.working (S.first R)).ordinary.smaller ∧ O.larger ⊆ (P.working (S.first R)).ordinary.larger ∧
    (S.plan R).working = (P.working (S.first R)).withRoom O := by
  have fit := (planOnNativeAnchorRoom_controls (S.answerPlan R) Ctx).1
  exact ⟨_, fit.2.2.2.2.2.2.2.2.2.2.2.1, fit.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩

/-- The ordinary room of a plan lies over the ordinary domain of the context. -/
theorem plan_box (R : PacketRequest m n k b) (t : Space n)
    (here : (fun j => (t j : ℂ)) ∈ (S.plan R).working.ordinary.larger) : t ∈ C.ordinaryDomain :=
  Ctx.ordinary_room (nativeAnchorDemand (S.answerPlan R).working) t here

/-- The chart of the new scalar: the chart of the context over its ordinary domain.
Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:36–57,223–241`. -/
def chart : FamilyCarrier Out := Ctx.carrier.onFrame S.same

theorem chart_carries (R : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b (S.plan R).working ι) :
    S.chart.Carries A ↔ Ctx.carrier.Carries A := Ctx.carrier.onFrame_carries S.same A (S.plan_box R)

theorem plan_ordinary (R : PacketRequest m n k b) (t : Space n)
    (here : (fun j => (t j : ℂ)) ∈ (S.plan R).working.ordinary.larger) : t ∈ Out.ordinaryDomain := by
  obtain ⟨O, _, large, eq⟩ := S.plan_working R
  rw [eq] at here
  exact P.ordinary _ t (large here)

/-- The selected real points of the new scalar are selected points of the context. -/
theorem targets_inside (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working) (q : ℕ) :
    T.point q ∈ C.realDomain := by
  refine S.same.symm.inside (T.point_admissible q) (Ctx.ordinary_room (nativeAnchorDemand (S.answerPlan R).working) _ ?_)
  exact (S.plan R).working.ordinary.closure_inside (subset_closure (T.ordinary_range q))

/-- Read the selected points at the context's plan for its anchors. -/
def nativeTargets (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working) :
    PacketTargets C (Ctx.plan (nativeAnchorDemand (S.answerPlan R).working)).working :=
  S.same.symm.targets T id strictMono_id (S.targets_inside R T) Set.Subset.rfl

/-- A measured history at a plan, on a history of the context's plan for its anchors.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:34–77`. -/
theorem store_plan (R : PacketRequest m n k b) (h : AnalyticNativeHistory (K := Out) Ctx growth)
    (request : h.state.request = (S.plan R).working)
    (native : (Ctx.availability.state h.native).request =
      (Ctx.plan (nativeAnchorDemand (S.answerPlan R).working)).working) :
    ∃ stored : AnsweredHistory Ctx.availability P, stored.state = h.state ∧ stored.native = h.native := by
  obtain ⟨O, small, large, eq⟩ := S.plan_working R
  obtain ⟨a, atRoom⟩ := S.rooms (S.first R) O small large
  have fit := (planOnNativeAnchorRoom_controls (S.answerPlan R) Ctx).2.1
  refine answeredHistory_of_native h a (request.trans (eq.trans atRoom.symm)) ?_ ?_
  · rw [native, atRoom, ← eq]
    exact ControlFit.of_refines fit
  · rw [native, atRoom]
    exact Ctx.availability.initial_joins _

/-- The independent anchors of the context with their profiles, histories and the replies of the plan.
Source: `02-flags.tex:581–630`; `03-separation.tex:91–112,1131–1166,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,717–785`. -/
theorem anchors (R : PacketRequest m n k b) (T : PacketTargets Out (S.plan R).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I : AnalyticProfiledHistories Ctx S.plan growth R T M) (history : ℕ → AnsweredHistory Ctx.availability P),
      ∀ q, (history q).state = polynomialAnchorState I.anchors I.bounds q := by
  let onContext : PacketTargets C (S.plan R).working :=
    S.same.symm.targets T id strictMono_id (S.targets_inside R T) Set.Subset.rfl
  obtain ⟨I, native⟩ := profiledHistoriesOnNativeRoom_with_requests Ctx S.carried S.answerPlan growth S.replies R T onContext
    rfl rfl rfl (fun E => S.same.flag E) (fun _ => rfl) (S.plan_rates R) d M affine
  choose history state _ using fun q =>
    S.store_plan R (I.history q) (congrArg PacketPathState.request (I.exact_state q)) (native q)
  exact ⟨I, history, fun q => (state q).trans (I.exact_state q)⟩

/-- The states on the answered requests, with their continuations and first anchors.
Source: `03-separation.tex:91–112,146–148,203–204,1211–1287`; `04-calculus.tex:34–77,95–158,288–304`. -/
def states : PolynomialHistoryStates S.plan growth where
  History := AnsweredHistory Ctx.availability P
  state := AnsweredHistory.state
  planned_joins := S.plan_joins
  next h R later _ := by
    obtain ⟨reached, base, collars, window⟩ := h.continues S.same S.carried R later
    exact ⟨reached, base, fun sign j held adjacent z present _ => collars sign j held adjacent present, window⟩
  through R T := by
    obtain ⟨I, history, exact⟩ := S.anchors R T 0 Fin.elim0 fun _ j => Fin.elim0 j
    exact ⟨I.anchors, I.bounds, history, exact⟩
  state_growth h := h.measured

#print axioms replies
#print axioms anchors
#print axioms states

end AnsweredSetup

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The selected answer names its admission before the family; its cuts
and all evaluated bounds belong to the literal reading. -/
def CarriedReservedWorkingReplies (chart : FamilyCarrier C) (plan : ∀ R, PlannedPacketRequest Out R)
    (reserve : PacketRequest m n k b → ℝ) (nonnegative : ∀ R, 0 ≤ reserve R)
    (growth : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (B : ControlledPacketTests F b (replyReferenceRequest (plan R).working (reserve R) (nonnegative R)) ι),
    B.InAngularRooms → chart.Carries B →
    let A := B.weaken (refines_replyReference (plan R).working (nonnegative R)) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ O : FlagPacketResponse A seed, PlannedCuts (plan R) O ∧ O.KeepsJoins ∧
        (∀ L, L.Refines (plan R).working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
        ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O

theorem PreparedScalarAnswers.answerReplies {chart : FamilyCarrier C}
    (P : PreparedScalarAnswers chart Out growth) (first : PacketRequest m n k b → P.Answer)
    (paid : ∀ R, PaysFiniteRequest R (P.working (first R))) :
    CarriedReservedWorkingReplies chart (fun R => (P.cuts (first R)).plan (paid R))
      (fun R => P.reserve (first R)) (fun R => P.reserve_nonnegative (first R)) growth := by
  intro R ι B angular carried
  dsimp only
  intro seed
  obtain ⟨O, family, cuts, grows, far, common, targets, losses⟩ := P.reply (first R) ι B angular carried seed
  exact ⟨O, cuts, O.keepsJoins_of_family_eq family, grows, far, common, targets, losses⟩

#print axioms PreparedScalarAnswers.answerReplies

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
