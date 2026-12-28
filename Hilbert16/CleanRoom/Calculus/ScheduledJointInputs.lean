import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledContextSelection
import Hilbert16.CleanRoom.Calculus.ScheduledFittedClasses
import Hilbert16.CleanRoom.Calculus.ScheduledJointFit
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common native demand prepares each scheduled member

The ordinary room and total reserve are those of the selected plan.
The native input therefore prepares the marked path of each member
with its prescribed retained angles.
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

theorem memberInputs (e : Fin v) (D : PacketData (L e).core) (plan : D.plan = (setup e).fitted)
    (reserve : D.familyReserve = (setup e).reserve)
    (bounds : SelectedPlanBounds (fun R => (select R).working) (fun R => S.reserve (select R).answer + ctx.familyReserve R))
    (old : ScheduledPlanClasses ctx) (paths : RoomComplexPathSupply C ctx) (parent : ScheduledHalfInputs paths)
    (T : RoomComplexPathSupply (L e).core D)
    (ready : ∀ R Q, PreparedComplexReady D paths (setup e).native R Q → T.ready R Q)
    (germs : ZeroGermsAgree (L e).core) :
    ScheduledPlanClasses D ∧ ScheduledHalfInputs T ∧ PreparedRetainedReplyInputsInReservedClasses D T := by
  let working := fun R => (select R).working
  have limits : SelectedPlanBounds working D.familyReserve := by
    rw [reserve]
    exact bounds
  have common : fittedDemand D working = S.sharedReference select := by
    funext R
    unfold fittedDemand sharedReference
    simp only [reserve]
    rfl
  have native : (setup e).native = fittedDemand D working :=
    (funext (S.sharedReference_eq shape inside carrier carried select e)).trans common.symm
  refine limits.reservedInputs old ?_ parent ?_ germs
  · intro R
    rw [plan, common]
    exact S.fitted_eq shape inside carrier carried select e R
  · rw [← native]
    exact ready

#print axioms memberInputs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
