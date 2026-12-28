import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawAskedGrowth
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexNativePreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexSupplyAssembly
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameLifts
import Hilbert16.CleanRoom.Tools.JointLawOuterRoom
import Hilbert16.CleanRoom.Tools.JointLawPositiveThinReplies
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawUniformLeftSlack
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.InterpolationReady
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The complex continuation of the frame datum, from its replies

The frame datum accepts two kinds of evaluated families: thin families with a left slack, which are lifted through the
served tests of a first answer, and families at the marks with carried histories, which are lifted by themselves. A ready
input pays the output's plan, higher orders, a higher side weight, half its join ceilings and a longer backstep, and the
inner part of the output's ordinary room. The accepted families are lifted at the marks of their free paths at every
ready input, so replies of the accepted kinds give the complex continuation at the marks. The replies are thin: the depth of the service is positive on a room about the output's
plan, and once the common threshold of a uniform left slack is ready on the rooms of a reply, it has its left slack.
Source: `03-separation.tex:78–112,132–172,1211–1287`; `04-calculus.tex:34–77,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A request with higher orders and side weight, half the join ceilings and a backstep longer than the given one
and than a given bound. -/
def frameRaisedDemand (W : PacketRequest m n k b) (jets : ℕ) (side back : ℝ) (order : ℕ) : PacketRequest m n k b :=
  { W with
    jetOrder := max W.jetOrder jets
    taylorOrder := max W.taylorOrder (max jets (max 12 (order + 2)))
    minimumSideWeight := max W.minimumSideWeight side
    minimumSideWeight_positive := lt_max_of_lt_left W.minimumSideWeight_positive
    maximumJoinEpsilon := fun j => W.maximumJoinEpsilon j / 2
    maximumJoinEpsilon_positive := fun j => half_pos (W.maximumJoinEpsilon_positive j)
    backstep := max W.backstep back + 1
    backstep_positive := by linarith [W.backstep_positive, le_max_left W.backstep back] }

theorem frameRaisedDemand_pays (W : PacketRequest m n k b) (jets : ℕ) (side back : ℝ) (order : ℕ) :
    PaysFiniteRequest W (frameRaisedDemand W jets side back order) :=
  ⟨⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_max_left _ _,
    fun j => half_le_self (W.maximumJoinEpsilon_positive j).le, fun _ h => h, Subset.rfl, le_max_left _ _,
    le_max_left _ _, by change W.backstep ≤ max W.backstep back + 1; linarith [le_max_left W.backstep back], Subset.rfl,
    Subset.rfl, fun _ h => h⟩,
    fun _ h => h, le_rfl, le_rfl⟩

/-- A request which refines a raised demand has its orders, side weight, join ceilings and a backstep beyond the given
one. -/
theorem frameRaisedDemand_reads {W Q U : PacketRequest m n k b} {jets order : ℕ} {side back : ℝ}
    (paid : (frameRaisedDemand W jets side back order).Refines Q) (fit : Q.Refines U) :
    jets ≤ U.jetOrder ∧ jets ≤ U.taylorOrder ∧ side ≤ U.minimumSideWeight ∧
      (∀ j, 2 * U.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) ∧ back < U.backstep ∧
      12 ≤ U.taylorOrder ∧ order + 2 ≤ U.taylorOrder := by
  obtain ⟨-, -, -, -, sideU, epsU, -, -, jetU, taylorU, backU, -, -, -⟩ := paid.trans fit
  change max W.minimumSideWeight side ≤ U.minimumSideWeight at sideU
  change ∀ j, U.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j / 2 at epsU
  change max W.jetOrder jets ≤ U.jetOrder at jetU
  change max W.taylorOrder (max jets (max 12 (order + 2))) ≤ U.taylorOrder at taylorU
  change max W.backstep back + 1 ≤ U.backstep at backU
  have backMax := le_max_right W.backstep back
  have inner := (le_max_right W.taylorOrder (max jets (max 12 (order + 2)))).trans taylorU
  refine ⟨(le_max_right _ _).trans jetU, (le_max_left _ _).trans inner, (le_max_right _ _).trans sideU,
    fun j => by linarith [epsU j], by linarith, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans inner
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans inner

/-- Raised demands of requests which agree before the ceiling, at one number of jets and one order, agree before it. -/
theorem frameRaisedDemand_sameBeforeCeiling {W W' : PacketRequest m n k b} (h : W.SameBeforeCeiling W') {jets jets' : ℕ}
    (same : jets' = jets) (side side' back back' : ℝ) (order : ℕ) :
    (frameRaisedDemand W jets side back order).SameBeforeCeiling (frameRaisedDemand W' jets' side' back' order) := by
  subst same
  exact ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations,
    congrArg (max · jets') h.jetOrder, congrArg (max · (max jets' (max 12 (order + 2)))) h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

/-- The inputs of requests which agree before the ceiling, and whose plans agree before it, agree before it. -/
theorem plannedInterpolationRequest_sameBeforeCeiling (D : PacketData C) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') (plans : (D.plan R).working.SameBeforeCeiling (D.plan R').working) (N : ℕ) :
    (plannedInterpolationRequest D R N).SameBeforeCeiling (plannedInterpolationRequest D R' N) :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations,
    congrArg₂ (fun a c => max (max a c) (max D.coherenceOrder N)) h.jetOrder plans.jetOrder,
    congrArg₂ (fun a c => max (max a c) (max (max D.coherenceOrder 1 + 2) (N + 2))) h.taylorOrder plans.taylorOrder,
    plans.angularBufferPowers, plans.safeIntervalLength, plans.collarWindowConstant, h.ordinary,
    h.ordinaryDomainRequirements⟩

/-- A marked sample supply gives the lifts of a finite input preparation. -/
theorem FiniteComplexInputPreparation.sampleLifts_of_marked {data : PacketData C}
    {native : PacketRequest m n k b → PacketRequest m n k b → Prop} (P : FiniteComplexInputPreparation data native)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} (rooms : SupplyRooms C data) (evaluations : DatumEvaluationRooms C data)
    (marked : MarkedSamples mark rooms evaluations P.ready) : P.SampleLifts rooms evaluations := by
  intro R Q ready ι A E accepted covers room taylor atoms order μ
  obtain ⟨K, H, names, lift⟩ := marked R Q ready ι A E accepted covers room taylor atoms order μ
  refine ⟨K, H, names, fun points anchor jets far domain inside occurs nonreal incident ordinary => ?_⟩
  obtain ⟨L, request, room', accepts, prefixL, -, -, zero, affine⟩ :=
    lift points ⟨anchor, jets, far, domain, inside, occurs, nonreal, incident, ordinary⟩
  exact ⟨L, request, room', accepts, prefixL, zero, affine⟩

/-- The finite ready baseline of each output request, given explicitly: the input of the working request of its plan
(`plannedInterpolationRequest`). Its enlargements keep the controls of that plan.
Source: 03-separation.tex:91–112,142–172; 04-calculus.tex:34–77,223–241,695–713. -/
def plannedInputPreparation {Out : PacketCore Tag F n b} (data : PacketData Out) :
    FiniteComplexInputPreparation data (fun _ _ => True) where
  demand R := plannedInterpolationRequest data (data.plan R).working 0
  pays R := by
    obtain ⟨refines, -, buffers, safe, collar, -⟩ := (plannedInterpolationRequest_retaining data R 0).1.1.1
    exact ⟨refines, buffers, safe, collar⟩
  joins R := (plannedInterpolationRequest_retaining data R 0).1.1.1.2.1
  prepared R W paid retained := by
    have h : plannedComplexRetargetingReady data R (plannedInterpolationRequest data (data.plan R).working 0) :=
      ⟨(plannedInterpolationRequest_retaining data R 0).1, (plannedInterpolationRequest_retaining data R 0).2.1⟩
    exact ⟨plannedComplexRetargetingReady_enlarge data R _ W h paid.refines
      (retained.trans (plannedInterpolationRequest_retaining data R 0).1.1.1.2.1.symm) paid.buffers paid.safe
      paid.collar, trivial⟩

#print axioms plannedInputPreparation

/-- Admitted replies on the ready families whose thresholds read rates and gaps only, keeping the joins of the family,
with such thresholds, growing at
the output growth with such thresholds at every growth extension and at every request whose labels, uses, derivative
words and transitions the working request asks, started and ready at the forward targets of one common far threshold
and absorbing their source losses.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:40–77,101–122,228–231,288–310. -/
def FiniteComplexInputPreparation.ForwardReplies {data : PacketData C}
    {native : PacketRequest m n k b → PacketRequest m n k b → Prop} (P : FiniteComplexInputPreparation data native)
    (rooms : SupplyRooms C data) (evaluations : DatumEvaluationRooms C data) : Prop :=
  ∀ R Q, P.ready R Q → ∀ (ι : Type) (A : ControlledPacketTests F b (data.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    A.Covers (data.plan Q).comparisons → rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (data.plan Q).working.taylorOrder →
    (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ response : FlagPacketResponse A seed, response.KeepsJoins ∧
      evaluations.accepts Q ι response.family response.evaluation ∧
      rooms.familyRoom Q ι response.family ∧
      (∀ e ∈ response.family.threshold.comparisons, RateGapExpression e.1) ∧
      Nonempty (OrdinaryTaylorControl response.family (data.plan Q).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
      PlannedCuts (data.plan Q) response ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension Q → ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
        PacketLabelGrowthAt response.family response.evaluation L H (data.uniform_forward_anchors.growthBound L)) ∧
      (∀ L : PacketRequest m n k b, L.labels ⊆ (data.plan Q).working.labels →
        (∀ u ∈ L.domainUses, u ∈ (data.plan Q).working.domainUses) → L.derivatives ⊆ (data.plan Q).working.derivatives →
        (∀ t ∈ L.transitions, t ∈ (data.plan Q).working.transitions) → ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
        PacketLabelGrowthAt response.family response.evaluation L H (data.uniform_forward_anchors.growthBound L)) ∧
      (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets response far) ∧
      ResponseSourceLosses response

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

namespace OwnAnswers

variable {P : OwnAnswers V growth} (S : RoomService V near) (regime : PacketRegimeWitness C)
  (within : P.FirstRoomsIn S) (later : (P.trackedHistories S regime within).LaterFamilies)
  (targets : (P.trackedHistories S regime within).TargetFamilies)
  (probes : (P.trackedHistories S regime within).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)

/-- The depth of the first rooms of the service. -/
def serviceDepth : RayDepth V.chart := S.depth

theorem serviceDepth_serves (W : PacketRequest m n k b) (below : S.Below W) :
    ServesRoomsIn V.chart V.mark V.order V.power near (serviceDepth S) W := by
  obtain ⟨T, jet, taylor, under⟩ := below
  exact S.servesRooms T W jet taylor under

/-- The working request of the plan of a request, with the inner part of its ordinary room. -/
def innerDemand (Pa : OwnAnswers V growth) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { (Pa.plan R).working with ordinary := innerRoom (Pa.plan R).working.ordinary }

theorem innerDemand_sameBeforeCeiling (Pa : OwnAnswers V growth) {R R' : PacketRequest m n k b}
    (h : (Pa.plan R).working.SameBeforeCeiling (Pa.plan R').working) :
    (Pa.innerDemand R).SameBeforeCeiling (Pa.innerDemand R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, congrArg innerRoom h.ordinary,
    h.ordinaryDomainRequirements⟩

include S within in
/-- A room about the closure of the inner part of the plan's room of a request, inside the neighbourhood of the service.
-/
theorem exists_positivityRoom (R : PacketRequest m n k b) :
    ∃ room : OrdinaryRoom n b, closure (innerRoom (P.plan R).working.ordinary).larger ⊆ room.smaller ∧
      room.larger ⊆ near :=
  exists_outerRoom (innerRoom (P.plan R).working.ordinary).larger_compact_closure
    (innerRoom (P.plan R).working.ordinary).larger_convex.closure
    (subset_closure ((innerRoom (P.plan R).working.ordinary).closure_inside
      (subset_closure (innerRoom (P.plan R).working.ordinary).contains_germ)))
    S.neighbourhood.opened ((innerRoom_box _).trans (within.1 R))

/-- The request at which the depth of the service is positive on the plan of a request. -/
def positivityRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { (P.plan R).working with ordinary := (exists_positivityRoom S within R).choose }

theorem positivityRequest_within (R : PacketRequest m n k b) :
    (positivityRequest S within R).ordinary.larger ⊆ near :=
  (exists_positivityRoom S within R).choose_spec.2

variable (classes : P.ClassOrders S.ceiling)

/-- The bound of the orders of the first answer of a request, which depends only on the data before the ceiling. -/
def classBound (R : PacketRequest m n k b) : ℕ :=
  Classical.choose classes R

include classes in
theorem classBound_spec (R : PacketRequest m n k b) :
    (P.answers.working (P.first R)).jetOrder ≤ classBound S classes R ∧
      (P.answers.working (P.first R)).taylorOrder ≤ classBound S classes R ∧
      ∀ j, (P.answers.working (P.first R)).maximumJoinEpsilon j ≤ S.ceiling (classBound S classes R) j :=
  (Classical.choose_spec classes).2.1 R

include classes in
/-- The plans of requests which agree before the ceiling agree before it. -/
theorem plan_sameBeforeCeiling {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (P.plan R).working.SameBeforeCeiling (P.plan R').working :=
  (Classical.choose_spec classes).2.2 R R' h

/-- Requests which agree before the ceiling have one bound. -/
theorem classBound_eq {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    classBound S classes R' = classBound S classes R :=
  (Classical.choose_spec classes).1 R R' h

/-- The service serves the first answer of a request at the number of jets of the bound of its class. -/
theorem servesAtClass (R : PacketRequest m n k b) :
    ServesRoomsOwn V.chart V.mark V.order V.power near (serviceDepth S) (S.jets (classBound S classes R))
      (P.answers.working (P.first R)) :=
  (S.servesRoomsWith _ _ (classBound_spec S classes R).1 (classBound_spec S classes R).2.1
    (classBound_spec S classes R).2.2).self

/-- The service serves the request at which the depth is positive at the number of jets of the bound of the class. -/
theorem servesPositivity (R : PacketRequest m n k b) :
    ServesRoomsOwn V.chart V.mark V.order V.power near (serviceDepth S) (S.jets (classBound S classes R))
      (positivityRequest S within R) :=
  (S.servesRoomsWith (classBound S classes R) (positivityRequest S within R) (classBound_spec S classes R).1
    (classBound_spec S classes R).2.1 (classBound_spec S classes R).2.2).self

/-- The number of jets of the positive depth at the plan of a request: it depends only on the bound of its class. -/
def positivityJets (R : PacketRequest m n k b) : ℕ :=
  max (max (exists_positiveThinReplyWith S (depth := serviceDepth S) regime P.forwardReplies).choose
    (2 * S.jets (classBound S classes R) + 2)) 2

/-- The accepted evaluations of the frame datum: thin families with a left slack, and families at the marks with
carried histories. Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:46–77,223–241,663–713,751–817`. -/
def frameAccepts :
    DatumEvaluationRooms C ((P.trackedHistories S regime within).datum regime later targets probes order coherence) where
  accepts R _ A E := SlackThinRooms (serviceDepth S) A ∨
    MarkedHistories (data := (P.trackedHistories S regime within).datum regime later targets probes order coherence)
      V.mark R A E

variable (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) (atMarks : ReadsAtMarks V.carrier V.mark C)
  (main : TerminalMarksFree C.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))

/-- The number of jets, the side weight and the bound of the backstep which the thin lifts and the positive depth at an
output request ask of the input. The number of jets depends only on the bound of the class of the request before the
ceiling. -/
def thinControls (R : PacketRequest m n k b) : ℕ × ℝ × ℝ :=
  (max (max (frame_thinLiftsWith S regime within orders atMarks main backgrounds later targets probes order coherence
      (frameAccepts S regime within later targets probes order coherence) (fun _ _ _ _ held => Or.inr held)
      (depth := serviceDepth S)).choose (2 * S.jets (classBound S classes R) + 2))
      (positivityJets S regime classes R),
    ((frame_thinLiftsWith S regime within orders atMarks main backgrounds later targets probes order coherence
      (frameAccepts S regime within later targets probes order coherence) (fun _ _ _ _ held => Or.inr held)
      (depth := serviceDepth S)).choose_spec R (servesAtClass S classes R)).choose,
    max ((frame_thinLiftsWith S regime within orders atMarks main backgrounds later targets probes order coherence
      (frameAccepts S regime within later targets probes order coherence) (fun _ _ _ _ held => Or.inr held)
      (depth := serviceDepth S)).choose_spec R (servesAtClass S classes R)).choose_spec.choose
      ((exists_positiveThinReplyWith S (depth := serviceDepth S) regime P.forwardReplies).choose_spec
        (positivityRequest S within R) (servesPositivity S within classes R) (positivityRequest_within S within R)).choose)

/-- Requests which agree before the ceiling ask one number of jets of the input. -/
theorem thinControls_jets_eq {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R').1 =
      (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R).1 := by
  show max (max _ (2 * S.jets (classBound S classes R') + 2)) (positivityJets S regime classes R') =
    max (max _ (2 * S.jets (classBound S classes R) + 2)) (positivityJets S regime classes R)
  rw [positivityJets, positivityJets, classBound_eq S classes h]

/-- What a ready input of the frame datum pays: the output's plan, the controls of the thin lifts and of the positive
depth at the output, and the inner part of the output's ordinary room. -/
def FrameNative (R Q : PacketRequest m n k b) : Prop :=
  PaysFiniteRequest (P.plan R).working Q ∧
    PaysFiniteRequest (frameRaisedDemand (P.plan R).working
      (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R).1
      (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R).2.1
      (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R).2.2 order) Q ∧
    PaysFiniteRequest (P.innerDemand R) Q

/-- The finite demands which a ready input of the frame datum pays besides the baseline of the datum: the output's plan,
the controls of the thin lifts and of the positive depth at the output, and the inner part of the output's room. -/
def frameDemands (R : PacketRequest m n k b) : List (PacketRequest m n k b) :=
  [(P.plan R).working,
    frameRaisedDemand (P.plan R).working (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R).1
      (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R).2.1
      (thinControls S regime within later targets probes order coherence classes orders atMarks main backgrounds R).2.2 order,
    P.innerDemand R]

/-- What a ready input of the frame datum pays: the baseline of the datum at the output and the finite demands of the
frame. -/
def frameDemand (R : PacketRequest m n k b) : PacketRequest m n k b :=
  appendFiniteDemand
    ((plannedInputPreparation
      ((P.trackedHistories S regime within).datum regime later targets probes order coherence)).demand R)
    (frameDemands S regime within later targets probes order coherence classes orders atMarks main backgrounds R)

theorem frameDemand_offers (R : PacketRequest m n k b) :
    PaysFiniteRequest R (frameDemand S regime within later targets probes order coherence classes orders atMarks main backgrounds R) ∧
      (frameDemand S regime within later targets probes order coherence classes orders atMarks main backgrounds R).retainedJoins =
        R.retainedJoins ∧
      ∀ Q, PaysFiniteRequest (frameDemand S regime within later targets probes order coherence classes orders atMarks main backgrounds R) Q →
        Q.retainedJoins = R.retainedJoins →
        plannedComplexRetargetingReady
          ((P.trackedHistories S regime within).datum regime later targets probes order coherence) R Q ∧
        FrameNative S regime within later targets probes order coherence classes orders atMarks main backgrounds R Q := by
  let base := plannedInputPreparation
    ((P.trackedHistories S regime within).datum regime later targets probes order coherence)
  let demands := frameDemands S regime within later targets probes order coherence classes orders atMarks main backgrounds R
  obtain ⟨keeps, pays⟩ := appendFiniteDemand_pays (base.demand R) demands
  have joins : (appendFiniteDemand (base.demand R) demands).retainedJoins = R.retainedJoins := by
    refine (appendFiniteDemand_retainedJoins demands fun U held => ?_).trans (base.joins R)
    rw [base.joins R]
    simp only [demands, frameDemands, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl <;> exact (P.joins R).le
  refine ⟨(base.pays R).trans keeps, joins, fun Q paid same => ?_⟩
  exact ⟨(base.prepared R Q (keeps.trans paid) same).1, (pays _ List.mem_cons_self).trans paid,
    (pays _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans paid,
    (pays _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))).trans paid⟩

/-- The ready inputs of the frame datum. Source: `03-separation.tex:91–112,132–172,187–205,1211–1218`;
`04-calculus.tex:46–77,223–241,663–713`. -/
def framePreparation :
    FiniteComplexInputPreparation ((P.trackedHistories S regime within).datum regime later targets probes order coherence)
      (FrameNative S regime within later targets probes order coherence classes orders atMarks main backgrounds) where
  demand := frameDemand S regime within later targets probes order coherence classes orders atMarks main backgrounds
  pays R := (frameDemand_offers S regime within later targets probes order coherence classes orders atMarks main backgrounds R).1
  joins R := (frameDemand_offers S regime within later targets probes order coherence classes orders atMarks main backgrounds R).2.1
  prepared R := (frameDemand_offers S regime within later targets probes order coherence classes orders atMarks main backgrounds R).2.2

/-- The demands of requests which agree before the ceiling agree before it: the plans, the numbers of jets and the
inner rooms are those of the class. -/
theorem frameDemand_sameBeforeCeiling {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (frameDemand S regime within later targets probes order coherence classes orders atMarks main backgrounds R).SameBeforeCeiling (frameDemand S regime within later targets probes order coherence classes orders atMarks main backgrounds R') := by
  have plans := plan_sameBeforeCeiling S classes h
  have plans₂ := plan_sameBeforeCeiling S classes plans
  exact appendFiniteDemand_sameBeforeCeiling
    (plannedInterpolationRequest_sameBeforeCeiling
      ((P.trackedHistories S regime within).datum regime later targets probes order coherence) plans plans₂ 0)
    (List.Forall₂.cons plans (List.Forall₂.cons
      (frameRaisedDemand_sameBeforeCeiling plans (thinControls_jets_eq S regime within later targets probes order coherence classes orders atMarks main backgrounds h) _ _ _ _ order)
      (List.Forall₂.cons (OwnAnswers.innerDemand_sameBeforeCeiling P plans) List.Forall₂.nil)))

set_option maxHeartbeats 1000000 in
/-- The accepted families of the frame datum are lifted at the marks of their free paths at every ready input.
Source: `03-separation.tex:78–112,142–172,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/
theorem frame_markedSamples :
    MarkedSamples V.mark (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence)
      (framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).ready := by
  intro R Q ready ι A E accepted covers room taylor atoms jetsR μ
  have native :=
    ((framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).readiness
      ready).2
  obtain ⟨paidPlan, paidThin, -⟩ := native
  obtain ⟨angular, carried⟩ := (frameRooms S regime within later targets probes order coherence).family_of _ _ A room
  rcases accepted with thin | held
  · obtain ⟨jetQ, taylorQ, sideQ, joinsQ, backQ, twelve, coh⟩ :=
      frameRaisedDemand_reads paidThin.refines (P.plan Q).refines
    have spec := ((frame_thinLiftsWith S regime within orders atMarks main backgrounds later targets probes order coherence
      (frameAccepts S regime within later targets probes order coherence) (fun _ _ _ _ held => Or.inr held)
      (depth := serviceDepth S)).choose_spec R (servesAtClass S classes R)).choose_spec.choose_spec.2
    have explicit (i : ι) : ExplicitPath (A.test i).path ((A.test i).workingAnchor - (P.plan Q).working.backstep) :=
      (V.carrier_carries.mp carried).tuned i
    exact spec Q A E ((le_max_left _ _).trans jetQ) ((le_max_left _ _).trans taylorQ) sideQ joinsQ
      ((le_max_left _ _).trans_lt backQ) twelve coh angular carried explicit thin atoms jetsR μ
  · let paid := paidPlan.trans (P.paid Q)
    let B := fullRoomWeakenFamily A paid.refines A.commonBound le_rfl
    have admission : ((P.trackedHistories S regime within).datum regime later targets probes order coherence).Admits R B :=
      (familyAdmittedAt_zero _ B).mpr
        ⟨ControlledPacketTests.InAngularRooms.of_refines paid.refines (fun _ => rfl) angular,
          CarriedFamily.weaken carried paid.refines fun _ => rfl⟩
    obtain ⟨K, lift⟩ := held.marked_lifts_of_admission (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence) (fun _ _ held => Or.inr held)
      paid admission ((P.joins Q).trans (ready.2.trans (P.joins R).symm))
      (fun _ held => (List.not_mem_nil held).elim) jetsR atoms
    exact ⟨K, A.threshold, fun e held => ⟨e, held, rfl⟩, fun points sample =>
      lift points sample.anchor sample.ready sample.inside⟩

set_option maxHeartbeats 1000000 in
/-- With a uniform left slack, the frame datum replies at every ready input with thin families with a left slack: the
depth of the service is positive on a room about the output's plan, which holds the ordinary box of the input's plan, and
the reply makes the common threshold of the left slack ready on its rooms.
Source: `02-flags.tex:288–291,581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,95–127,223–241,663–713,795–855`. -/
theorem frame_controlledReplies (slack : UniformLeftSlack F b) :
    (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ControlledReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence) := by
  obtain ⟨G₀, shape, leftSlack⟩ := slack (LeftSlack.blockShape_of_saturated regime.flag_saturated)
  intro R Q ready ι A seed _ room taylor
  obtain ⟨-, paidThin, paidInner⟩ :=
    ((framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).readiness
      ready).2
  obtain ⟨angular, carried⟩ := (frameRooms S regime within later targets probes order coherence).family_of _ _ A room
  obtain ⟨jetQ, taylorQ, -, -, backQ, -, -⟩ := frameRaisedDemand_reads paidThin.refines (P.plan Q).refines
  have spec := ((exists_positiveThinReplyWith S (depth := serviceDepth S) regime P.forwardReplies).choose_spec
    (positivityRequest S within R) (servesPositivity S within classes R)
    (positivityRequest_within S within R)).choose_spec.2
  have box : (P.plan Q).working.ordinary.larger ⊆ (positivityRequest S within R).ordinary.smaller := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, inQ, -⟩ := (P.plan Q).refines
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, inInner, -⟩ := paidInner.refines
    exact (inQ.trans inInner).trans (subset_closure.trans (exists_positivityRoom S within R).choose_spec.1)
  have explicit (i : ι) : ExplicitPath (A.test i).path ((A.test i).workingAnchor - (P.plan Q).working.backstep) :=
    (V.carrier_carries.mp carried).tuned i
  obtain ⟨O, keepsO, angularO, carriedO, taylorO, ordinaryO, laterO, cuts, grows, buffers, readyG, -, Θ, commonΘ,
    thin⟩ :=
    spec Q A ((le_max_right _ _).trans jetQ) ((le_max_right _ _).trans taylorQ) ((le_max_right _ _).trans_lt backQ)
      box angular carried explicit taylor seed G₀ fun e held => shape e held
  have tuned (i : ι) : TunedFreeRules (O.family.test i).path := (V.carrier_carries.mp carriedO).tunedRules i
  exact ⟨O, Or.inl ⟨buffers, leftSlack O.family tuned readyG, Θ, commonΘ, thin⟩, ⟨angularO, O.family, rfl, carriedO⟩, taylorO,
    ordinaryO, laterO, cuts, fun L ext => grows L (ext.refines.trans (P.plan Q).refines), keepsO⟩

/-- Growth with a threshold among the comparisons of a family whose threshold reads rates and gaps only is growth with
a threshold read on rates and gaps only. -/
theorem _root_.Hilbert16.Blueprint.PacketLabelGrowth.rateGap {R L : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ}
    (rates : ∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) (grow : PacketLabelGrowth A E L K) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧ PacketLabelGrowthAt A E L H K := by
  obtain ⟨H, among, growAt⟩ := grow
  refine ⟨H, fun e held => ?_, growAt⟩
  obtain ⟨t, heldT, same⟩ := among e held
  rw [same]
  exact rates t heldT

/-- The threshold of a response on a family whose threshold reads rates and gaps only reads rates and gaps only. -/
theorem _root_.Hilbert16.Blueprint.FlagPacketResponse.rateGap {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (rates : ∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) :
    ∀ e ∈ O.family.threshold.comparisons, RateGapExpression e.1 := by
  intro e held
  obtain ⟨t, heldT, same⟩ := O.family_threshold_expressions e held
  rw [same]
  exact rates t heldT

set_option maxHeartbeats 1000000 in
/-- With a uniform left slack, the frame datum answers on forward targets at every ready input: the thin reply of a
family whose threshold reads rates and gaps only is admitted, has such a threshold, grows with such thresholds at every
request below the working request of its plan, so also at every request whose labels, uses, derivative words and
transitions the working request asks, is started and ready at the forward targets of one common far threshold and
absorbs its source losses.
Source: `02-flags.tex:288–291,581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,95–127,223–241,288–310,663–713,795–855`. -/
theorem frame_forwardReplies (slack : UniformLeftSlack F b) :
    (framePreparation S regime within later targets probes order coherence classes orders atMarks main
      backgrounds).ForwardReplies (frameRooms S regime within later targets probes order coherence)
      (frameAccepts S regime within later targets probes order coherence) := by
  obtain ⟨G₀, shape, leftSlack⟩ := slack (LeftSlack.blockShape_of_saturated regime.flag_saturated)
  intro R Q ready ι A seed _ room taylor rates
  obtain ⟨-, paidThin, paidInner⟩ :=
    ((framePreparation S regime within later targets probes order coherence classes orders atMarks main backgrounds).readiness
      ready).2
  obtain ⟨angular, carried⟩ := (frameRooms S regime within later targets probes order coherence).family_of _ _ A room
  obtain ⟨jetQ, taylorQ, -, -, backQ, -, -⟩ := frameRaisedDemand_reads paidThin.refines (P.plan Q).refines
  have spec := ((exists_positiveThinReplyWith S (depth := serviceDepth S) regime P.forwardReplies).choose_spec
    (positivityRequest S within R) (servesPositivity S within classes R)
    (positivityRequest_within S within R)).choose_spec.2
  have box : (P.plan Q).working.ordinary.larger ⊆ (positivityRequest S within R).ordinary.smaller := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, inQ, -⟩ := (P.plan Q).refines
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, inInner, -⟩ := paidInner.refines
    exact (inQ.trans inInner).trans (subset_closure.trans (exists_positivityRoom S within R).choose_spec.1)
  have explicit (i : ι) : ExplicitPath (A.test i).path ((A.test i).workingAnchor - (P.plan Q).working.backstep) :=
    (V.carrier_carries.mp carried).tuned i
  obtain ⟨O, keepsO, angularO, carriedO, taylorO, ordinaryO, laterO, cuts, grows, buffers, readyG, forward, Θ,
    commonΘ, thin⟩ :=
    spec Q A ((le_max_right _ _).trans jetQ) ((le_max_right _ _).trans taylorQ) ((le_max_right _ _).trans_lt backQ)
      box angular carried explicit taylor seed G₀ fun e held => shape e held
  have tuned (i : ι) : TunedFreeRules (O.family.test i).path := (V.carrier_carries.mp carriedO).tunedRules i
  have ratesO := O.rateGap rates
  exact ⟨O, keepsO, Or.inl ⟨buffers, leftSlack O.family tuned readyG, Θ, commonΘ, thin⟩,
    ⟨angularO, O.family, rfl, carriedO⟩,
    ratesO, taylorO, ordinaryO, laterO, cuts,
    fun L ext => (grows L (ext.refines.trans (P.plan Q).refines)).rateGap ratesO,
    fun L labels uses words transitions => (labelGrowth_of_asked P.shape grows labels uses words transitions).rateGap ratesO,
    forward.1, forward.2⟩

#print axioms frameRaisedDemand_reads
#print axioms FiniteComplexInputPreparation.sampleLifts_of_marked
#print axioms frame_markedSamples
#print axioms exists_positivityRoom
#print axioms frame_controlledReplies
#print axioms Hilbert16.Blueprint.PacketLabelGrowth.rateGap
#print axioms Hilbert16.Blueprint.FlagPacketResponse.rateGap
#print axioms frame_forwardReplies

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
