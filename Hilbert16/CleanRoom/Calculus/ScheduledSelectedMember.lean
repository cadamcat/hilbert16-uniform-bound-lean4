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
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PositiveZeroGerms
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorReceipts
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledBoundedRecording
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledContextSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointFit
import Hilbert16.CleanRoom.Calculus.ScheduledJointInputs
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledMemberForward
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # The datum and marked continuation of a selected occurrence

The common list plan determines the ordinary rooms, the total reserve
and the native demand. The member inherits the control classes of the
earlier context. Positivity identifies the zero germs for the retained
inputs on this same path.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255`;
`04-calculus.tex:34–77,223–241,407–432,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out} {growth : PacketRequest m n k b → ℝ}
  {ctx : PacketData C} {P : ScheduledScalarData carrier Out growth}

/-- The anchor and sample state spaces continue on the same recorded
answers, including certified changes of the common start. -/
def ScheduledNativePlan.Evolves {area : Set (ComplexSpace n)} (B : ScheduledNativePlan ctx P area) : Prop :=
  ∃ step : ScheduledNativeState.Continues ctx P, B.Rebases step ∧
    PacketAvailability.ContinuesStates (ScheduledSampleState.Recorded ctx P)

namespace PreparedListAnswerData

variable {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  (S : PreparedListAnswerData V L G)
  (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
  (law : ScheduledPreparedFiniteListLaw V near order L)
  (frame : ctx.carrier = V.carrier) (retained : RetainedContinuation ctx V.mark)
  (select : ∀ R, ScheduledContextAnswer S ctx R)

local notation "setup" => S.selectedMemberPlan shape law.inside frame retained.histories select

set_option maxHeartbeats 4200000 in
theorem memberData (e : Fin v)
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R))
    (sources : (S.memberScalar shape law.inside e).JoinlessSources ctx)
    (rate : ctx.uniform_forward_anchors.rateConstant = 2)
    (bounds : SelectedPlanBounds (fun R => (select R).working) (fun R => S.reserve (select R).answer + ctx.familyReserve R))
    (level : ctx.coherenceOrder = order) (receipts : DatumReceipts ctx)
    (classes : ScheduledPlanClasses ctx) (paths : RoomComplexPathSupply C ctx)
    (marked : MarkedSamples V.mark paths.rooms paths.evaluations paths.ready)
    (parent : ScheduledHalfInputs paths) (evolves : (setup e).Evolves) :
    ∃ (D : PacketData (L e).core) (T : RoomComplexPathSupply (L e).core D),
      D.carrier = (V.toMember (L e) (law.inside e)).carrier ∧ D.coherenceOrder = order ∧
      D.uniform_forward_anchors.growthBound = G e ∧ D.plan = (setup e).fitted ∧
      CertifiedBoundedThrough D V.mark ∧ DatumReceipts D ∧ MarkedSamples V.mark T.rooms T.evaluations T.ready ∧ ForwardContinuation D T ∧
      ((L e).core.tree.array.IsPositive → PreparedRetainedReplyInputsInReservedClasses D T) := by
  obtain ⟨step, prepare, samples⟩ := evolves
  let B := setup e
  obtain ⟨regime⟩ := B.same.regime_exists ctx.regime
  let coherence := law.coherent e B.fitted
  let D := B.datum step regime prepare order coherence
  have backgrounds (i : Fin m) : TerminalMarksFree ((L e).core.backgroundAtlas i) := by
    rw [(L e).backgroundAtlas_frame]
    exact law.background_marks i
  have reads : ReadsAtMarks ctx.carrier V.mark (L e).core := frame.symm ▸ law.reads.2 e
  have covered (Q) : ctx.familyReserve Q ≤ B.reserve Q :=
    le_add_of_nonneg_left (S.reserve_nonnegative (select Q).answer)
  obtain ⟨T, lifts, forward, ready⟩ := B.markedForward step regime prepare coherence paths samples level.symm marked
    reads retained (law.marks e) backgrounds receipts.2.2.2.2
    (S.contextFit shape law.inside frame retained.histories select e) covered
  have calibrated := S.joinlessRecordings shape law.inside initial law.windows e sources B step
    regime prepare order coherence
  refine ⟨D, T, rfl, rfl, rfl, rfl, calibrated.bounded rfl rate rfl, B.receipts step regime prepare order coherence ⟨T⟩, lifts, forward, fun positive => ?_⟩
  exact (S.memberInputs shape law.inside frame retained.histories select e D rfl rfl bounds classes paths parent T
    (fun R Q h => by rw [ready]; exact h) (zeroGermsAgree_of_positive D positive)).2.2

#print axioms memberData

end PreparedListAnswerData
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
