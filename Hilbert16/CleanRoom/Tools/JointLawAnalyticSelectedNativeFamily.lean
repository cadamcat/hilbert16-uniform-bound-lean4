import Mathlib.Analysis.Real.Cardinality
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MarkedOverlap
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnalyticHistoriesOnNativeReply
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCofinalForwardReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFamilySelection
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawJointOrdinaryRoom
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLiftOnSampleReply
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSelectedRooms
import Hilbert16.CleanRoom.Tools.JointLawReplyAnchorClock
import Hilbert16.CleanRoom.Tools.JointLawRetainOrdinary
import Hilbert16.CleanRoom.Tools.JointLawRetainedFamilyRooms
import Hilbert16.CleanRoom.Tools.JointLawRetainedInventoryAvailability
import Hilbert16.CleanRoom.Tools.JointLawRetainedInventoryState
import Hilbert16.CleanRoom.Tools.JointLawRetainedNativeRawCoverage
import Hilbert16.CleanRoom.Tools.JointLawRetainedRoomEvaluation
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionAvailability
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionExtension
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionState
import Hilbert16.CleanRoom.Tools.JointLawSampleCutoffSeeds
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
import Hilbert16.CleanRoom.Tools.JointLawSampleOccurrence
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawSelectedReplyFamily
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # The measured analytic response on a certified native family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.InversePackets.DatumEstimates Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Hilbert16.CleanRoom.RateFamilyPreparation
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {Ctx : PacketData C}
  {plan : ∀ Q, PlannedPacketRequest Out Q} {V : PacketAvailability Out plan}
  (carried : CarriedHistories Ctx Ctx.availability) (growth : PacketRequest m n k b → ℝ)

include carried

/-- The measured output replies on the native angular rooms give certified
cofinal families, retaining the actual native history at each selected
index. The ordinary path and anchor are preserved on that cofinal tail.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–158,223–241,623–652,717–785. -/
theorem selectedAnalyticFamilyFromPreparedReply
    (P : PlannedPacketRequest Out R) (fit : P.working.Refines W) (spare : P.working.backstep + 2 ≤ W.backstep)
    (reply : ∀ (A : ControlledPacketTests F b P.working ℕ), A.InAngularRooms → Ctx.carrier.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ O : FlagPacketResponse A seed, PlannedCuts P O ∧ O.KeepsJoins ∧
        (∀ L, L.Refines P.working → PacketLabelGrowth O.family O.evaluation L (growth L)) ∧
        ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O)
    (flag : ∀ {T : PacketTest F n b P.working}, PacketFlagEvaluation C T → PacketFlagEvaluation Out T)
    (flagLift : ∀ {T : PacketTest F n b P.working} (E : PacketFlagEvaluation C T), (flag E).lift = E.lift)
    (base : V.History → Ctx.availability.History)
    (S : SelectedHistoryFamily Ctx.availability Ctx.uniform_forward_anchors.rateConstant W)
    (store : ∀ h : AnalyticNativeHistory (K := Out) Ctx growth, h.state.request = P.working →
      (Ctx.availability.state h.native).request = W → ∃ stored : V.History,
        V.state stored = h.state ∧ base stored = h.native)
    (certified : Ctx.uniform_forward_anchors.certified W S)
    (ordinary : RateGapOrdinaryGrowth S.family) (taylor : OrdinaryTaylorControl S.family P.working.taylorOrder) :
    ∃ (offset : ℕ) (J : SelectedHistoryFamily V Ctx.uniform_forward_anchors.rateConstant P.working),
      Ctx.uniform_forward_anchors.CofinalTransportCertificate base J growth ∧ J.GrowthAt R growth ∧
      ∀ q, (S.family.test (q + offset)).SameInputs (J.family.test q) ∧
        (J.family.test q).workingAnchor = (S.family.test (q + offset)).workingAnchor ∧
        (S.family.test (q + offset)).geometry.commonStart ≤ (J.family.test q).geometry.commonStart ∧
        (J.evaluation q).lift = (S.evaluation (q + offset)).lift ∧
        (J.family.test q).ordinary.domain = (S.family.test (q + offset)).ordinary.domain ∧
        ∀ sign j, ((J.family.test q).geometry.room sign j).domain ⊆
          ((S.family.test (q + offset)).geometry.room sign j).domain := by
  obtain ⟨N, A, E, angular, ⟨taylorA⟩, ordinaryA, powers, names, read⟩ :=
    selectedFamily_onRaisedSideRooms S fit spare ordinary taylor
  let flags (q : ℕ) := flag (E q)
  have seedMarks (q : ℕ) : (flags q).lift = (E q).lift := flagLift (E q)
  have held : Ctx.carrier.Carries A := carried.carries_family S.history S.request S.tests (fun q => q + N)
    (fun q => (read q).1) (fun q => (read q).2.2.1) (fun q => (powers q).le) ⟨taylorA⟩
  obtain ⟨O, _, keepsO, grows, H, numerical, targets, _⟩ := reply A angular held flags
  obtain ⟨answer, ordinaryReply, _, _, _, _, growthReply, targetsReply, _, keepsAnswer⟩ :=
    flagResponse_retains_ordinary O taylorA
  have measuredGrowth (L : PacketRequest m n k b) (paid : L.Refines P.working) :=
    growthReply L _ (grows L paid)
  have transport (q : ℕ) :
      (flags q).lift = ((Ctx.availability.state (S.history (q + N))).evaluation ()).lift :=
    (seedMarks q).trans ((read q).2.2.2.1.trans (S.lifts (q + N)).symm)
  obtain ⟨history, projected, selectedStates⟩ := analyticHistories_onNativeReply
    (S.family.reindex (fun q => q + N)) (fun q => S.history (q + N))
    (fun q => S.request (q + N)) (fun q => S.tests (q + N)) fit.2.2.2.2.2.2.2.2.2.2.1 A flags
    (fun q => (read q).1) (fun q => (read q).2.1.ge) transport
    (fun q => (read q).2.2.2.2.1) (fun q => (read q).2.2.2.2.2.2.2) answer (keepsAnswer keepsO) measuredGrowth
  have forward : A.UniformClockFreeThresholds :=
    S.forward.onCofinalInputs (tendsto_add_atTop_nat N) (fun q => (read q).1) (fun q => (read q).2.1)
      fit.2.2.2.2.2.2.2.2.2.2.1 (fun e held => ⟨e, names ▸ held, rfl⟩)
  have clock : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor :=
    fun e held => S.clock_split e (names ▸ held)
  have anchors : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop :=
    (S.anchors_far.comp (tendsto_add_atTop_nat N)).congr (fun q => (read q).2.1.symm)
  have rates (q : ℕ) (j : Fin m) (u : ℝ) (past : (A.test q).geometry.commonStart < u) :
      (A.test q).path.referenceLog j u ≤ Ctx.uniform_forward_anchors.rateConstant * (A.test q).path.rate j u := by
    unfold FreePath.rate
    rw [← (read q).1.2.1]
    exact S.rate (q + N) j u ((read q).2.2.1.trans_lt past)
  obtain ⟨parameters, _, geometry⟩ := angular
  obtain ⟨M, aligned, _⟩ := (targetsReply H targets).retains_clock_free_anchor_tail answer numerical forward
  let index (q : ℕ) := q + M
  let tail := FlagPacketResponse.selectRows answer index
  have before (q : ℕ) : (tail.family.test q).workingAnchor = (S.family.test (q + M + N)).workingAnchor :=
    (aligned (q + M) (Nat.le_add_left _ _)).trans (read (q + M)).2.1
  choose stored states projection using fun q : ℕ => store (history (index q))
    (congrArg PacketPathState.request (selectedStates (index q)))
    ((congrArg (fun h => (Ctx.availability.state h).request) (projected (index q))).trans (S.request (index q + N)))
  have sourceHistory (q : ℕ) : base (stored q) = S.history (q + M + N) :=
    (projection q).trans (projected (index q))
  have exactState (q : ℕ) : V.state (stored q) =
      ⟨P.working, tail.family.reindex (fun _ => q), fun _ => tail.evaluation q, tail.bounds.reindex (fun _ => q)⟩ :=
    (states q).trans (selectedStates (index q))
  let controls : UniformFamilyControls (A.reindex index) := {
    start := 0
    start_bound := fun q => (A.test (index q)).geometry_backstep.le.trans ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun q => (A.test (index q)).path_backstep.trans (le_max_left _ _)
    polylogPower := A.polylogBound
    polylog_bound := fun q => A.polylog_bound (index q)
    bufferPower := A.bufferBound
    buffer_bound := fun q => A.buffer_bound (index q)
    sideWeight := parameters.side
    side_weight_bound := fun q => (geometry (index q)).2.1.le
    epsilon := parameters.epsilon
    epsilon_positive := fun j => ((geometry 0).1 j) ▸ (A.test 0).geometry.epsilon_positive j
    epsilon_fixed := fun q => (geometry (index q)).1 }
  have tailForward : (A.reindex index).UniformClockFreeThresholds :=
    forward.onCofinalInputs (tendsto_add_atTop_nat M) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun _ => rfl) le_rfl (fun e h => ⟨e, h, rfl⟩)
  have tailKeeps : tail.KeepsJoins :=
    ⟨fun q j => (keepsAnswer keepsO).1 (index q) j,
      fun q sign j u hf hA => (keepsAnswer keepsO).2 (index q) sign j u hf hA⟩
  let J := selectedHistoryFamilyOnReply tail tailKeeps stored
    (fun q => congrArg PacketPathState.request (exactState q))
    (fun q => by rw [exactState q]; exact HEq.rfl)
    (fun q => by rw [exactState q])
    tailForward clock controls (anchors.comp (tendsto_add_atTop_nat M)) (fun q => rates (index q))
  have labels : J.GrowthAt R growth := by
    intro L ext
    have paid := ext.refines.trans P.refines
    refine ⟨framePolyLabelGrowth_reindex answer.family answer.evaluation index L _ (measuredGrowth L paid), fun q => ?_⟩
    change PacketLabelGrowth (V.state (stored q)).family (V.state (stored q)).evaluation L _
    rw [states q]
    exact (history (index q)).growth L (((congrArg PacketPathState.request (selectedStates (index q))).symm) ▸ paid)
  refine ⟨M + N, J, ?_, labels, fun q => ?_⟩
  · refine ⟨⟨_, S, (fun q => (q + M) + N), (tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat M),
      ⟨sourceHistory, ?_, ?_⟩, certified⟩, ?_⟩
    · intro e held
      exact answer.retained_threshold_expressions e (names.symm ▸ held)
    · intro e held
      obtain ⟨t, paid, equal⟩ := answer.family_threshold_expressions e held
      exact ⟨t, names ▸ paid, equal⟩
    · exact fun L ext =>
        framePolyLabelGrowth_reindex answer.family answer.evaluation (fun q => q + M) L _
          (measuredGrowth L ext.refines)
  · have jAnchor := (aligned (q + M) (by omega)).trans (read (q + M)).2.1
    have same := concatenatePath (read (q + M)).1 (answer.same_inputs (q + M))
    have earlier : (S.family.test (q + M + N)).geometry.commonStart ≤ (answer.family.test (q + M)).geometry.commonStart := by
      rw [(S.family.test (q + M + N)).geometry_backstep, (answer.family.test (q + M)).geometry_backstep, jAnchor]
      exact sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
    have marks : (answer.evaluation (q + M)).lift = (S.evaluation (q + M + N)).lift := by
      funext sign j
      exact (answer.lifts (q + M) sign j).trans (congrFun (congrFun
        ((seedMarks (q + M)).trans (read (q + M)).2.2.2.1) sign) j)
    have domain : (answer.family.test (q + M)).ordinary.domain = (S.family.test (q + M + N)).ordinary.domain :=
      (congrArg OrdinaryTest.domain (ordinaryReply (q + M))).trans (read (q + M)).2.2.2.2.2.1
    have nested sign j := (answer.domain_subset (q + M) sign j).trans ((read (q + M)).2.2.2.2.2.2.1 sign j)
    rw [← Nat.add_assoc q M N]
    exact ⟨same, jAnchor, earlier, marks, domain, nested⟩

#print axioms selectedAnalyticFamilyFromPreparedReply

end Hilbert16.CleanRoom.JointGrowth
