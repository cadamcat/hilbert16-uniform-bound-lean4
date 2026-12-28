import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledContextSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledJointPlans
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # The common ordinary room and the literal stored cuts

The choice of a native room is shared by all members of the list.
It depends on the common working request and on the total reserve,
before any member of a test family is chosen.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {ctx : PacketData C}
  (S : PreparedListAnswerData V L G)
  (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
  (inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain)
  (carrier : ctx.carrier = V.carrier) (carried : CarriedHistories ctx ctx.availability)
  (select : ∀ R, ScheduledContextAnswer S ctx R)

local notation "setup" => S.selectedMemberPlan shape inside carrier carried select

def sharedReference (R : PacketRequest m n k b) :=
  nativeAnchorDemand (replyReferenceRequest (select R).working (S.reserve (select R).answer + ctx.familyReserve R)
    (add_nonneg (S.reserve_nonnegative _) (ctx.familyReserve_nonnegative _)))

theorem sharedReference_eq (e : Fin v) (R : PacketRequest m n k b) :
    (setup e).native R = S.sharedReference select R := by
  have work : ((setup e).firstPlan R).working = (select R).working := (select R).common e
  unfold ScheduledAnchorPlan.native reservedNativeAnchorDemand
  rw [work]
  rfl

theorem fitted_eq (e : Fin v) (R : PacketRequest m n k b) :
    ((setup e).fitted R).working =
      (select R).working.withRoom (ctx.plan (S.sharedReference select R)).working.ordinary := by
  have work : ((setup e).firstPlan R).working = (select R).working := (select R).common e
  change ((setup e).firstPlan R).working.withRoom (ctx.plan ((setup e).native R)).working.ordinary = _
  rw [work, S.sharedReference_eq shape inside carrier carried select e R]

theorem contextFit (e : Fin v) (R : PacketRequest m n k b) :
    (ctx.plan R).working.Refines (((setup e).fitted R).working.withItems (ctx.plan R).working) := by
  rw [S.fitted_eq shape inside carrier carried select e R]
  let a := select R
  let U := S.sharedReference select R
  have fit : a.working.Refines (ctx.plan U).working :=
    ((refines_replyReference a.working (add_nonneg (S.reserve_nonnegative a.answer) (ctx.familyReserve_nonnegative R))).trans
      (nativeAnchorDemand_refines _)).trans (ctx.plan U).refines
  apply a.fits.trans
  exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl,
    le_rfl, le_rfl, le_rfl, fit.exceptAngles.smaller, fit.exceptAngles.larger, fun _ h => h⟩

theorem jointPlan (data : ∀ e, PacketData (L e).core) (plans : ∀ e, (data e).plan = (setup e).fitted)
    (R : PacketRequest m n k b) :
    ∃ p : ScheduledJointPlan S data R, p.answer = (select R).answer := by
  let a := select R
  let U := S.sharedReference select R
  have fit : a.working.Refines (ctx.plan U).working :=
    ((refines_replyReference a.working (add_nonneg (S.reserve_nonnegative a.answer) (ctx.familyReserve_nonnegative R))).trans
      (nativeAnchorDemand_refines _)).trans (ctx.plan U).refines
  refine ⟨⟨a.answer, a.working, (ctx.plan U).working.ordinary, a.on, a.common, fit.exceptAngles.smaller,
    fit.exceptAngles.larger, (plannedRequest_pays _).trans a.native, fun e => ?_⟩, rfl⟩
  rw [plans]
  exact S.fitted_eq shape inside carrier carried select e R

#print axioms sharedReference_eq
#print axioms contextFit
#print axioms jointPlan

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
