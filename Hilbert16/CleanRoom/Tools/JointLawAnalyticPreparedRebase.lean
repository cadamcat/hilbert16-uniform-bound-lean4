import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Tools.JointLawAnalyticExactStarts
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Tools.JointLawReplyCommonShift
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawSuccessorsFromFixedReply
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
/-! # The common analytic continuation from its prepared later reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.PacketCalculus Hilbert16.FramePolynomial
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R Q W : PacketRequest m n k b}
  {Ctx : PacketData C} (growth : PacketRequest m n k b → ℝ)
  {plan : ∀ Q, PlannedPacketRequest Out Q} {V : PacketAvailability Out plan}

local notation "rate" => Ctx.uniform_forward_anchors.rateConstant

/-- The measured later family has already retained the earlier paths,
angles, joins and ordinary range. This reply precedes the final common
successor shift, and carries its actual native source certificate.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–158,223–241,623–652. -/
structure PreparedCofinalAnalyticRebaseReply (base : V.History → Ctx.availability.History)
    (old : SelectedHistoryFamily V rate R) (Q W : PacketRequest m n k b) where
  refines : Q.Refines W
  extension : LaterRequestExtension R W
  fit : OrdinaryRoomFits Out (R.withRoom Q.ordinary) W
  retained : W.retainedJoins = Q.retainedJoins
  collar : Q.collarWindowConstant ≤ W.collarWindowConstant
  inputFamily : ControlledPacketTests F b W ℕ
  seed : ∀ i, PacketFlagEvaluation Out (inputFamily.test i)
  response : FlagPacketResponse inputFamily seed
  reply : SelectedHistoryFamily V rate W
  onReply : reply.family = response.family
  certificate : Ctx.uniform_forward_anchors.CofinalTransportCertificate base reply growth
  grows : reply.GrowthAt Q growth
  workingGrowth : ∀ L, L.Refines W → PacketLabelGrowth reply.family reply.evaluation L (growth L)
  forward : inputFamily.UniformClockFreeThresholds
  targetThreshold : RateThreshold m
  numerical : CommonFar inputFamily targetThreshold
  targets : ResponseAtTargets response targetThreshold
  delay : ℝ
  anchors : ∀ q, (inputFamily.test q).workingAnchor ≤ (old.family.test q).workingAnchor + delay
  path : ∀ q, SamePacketPath (old.family.test q) (reply.family.test q)
  lifts : ∀ q, (reply.evaluation q).lift = (old.evaluation q).lift
  joins : ∀ q sign j, j ∈ R.retainedJoins →
    (reply.family.test q).geometry.epsilon j = (old.family.test q).geometry.epsilon j ∧
    (∀ u, ((reply.family.test q).geometry.room sign j).start < u →
      ((old.family.test q).geometry.room sign j).start < u →
      ((reply.family.test q).geometry.room sign j).good u = ((old.family.test q).geometry.room sign j).good u) ∧
    ∀ z ∈ ((reply.family.test q).geometry.room sign j).collar,
      ((old.family.test q).geometry.room sign j).start < z.re →
        z ∈ ((old.family.test q).geometry.room sign j).collar
  expressions : ExpressionsKept old.family reply.family
  clock : ∃ t ∈ reply.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
  phase : UniformHorizontalPhase reply.family
  rooms : ∀ i sign j z, z ∈ ((reply.family.test i).geometry.room sign j).domain →
    ((old.family.test i).geometry.room sign j).start < z.re →
    z ∈ ((old.family.test i).geometry.room sign j).domain

/-- The later compatible source is prepared on the actual earlier
certified family. It must pay the new finite inventory while continuing
its retained paths, collars and joins. The later request keeps the demands of
the held joins, and its room fits the new background coefficients.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287;
04-calculus.tex:34–77,95–158,223–241,623–652. -/
def PreparedCofinalAnalyticRebaseReplies (base : V.History → Ctx.availability.History) : Prop :=
  ∀ (R : PacketRequest m n k b) (old : SelectedHistoryFamily V rate R),
    Ctx.uniform_forward_anchors.CofinalTransportCertificate base old growth →
    ∀ (Q : PacketRequest m n k b), LaterRequestExtension R Q → HeldDemandsKept R Q →
    (∀ q sign (j : Fin m) z, z ∈ ((old.family.test q).geometry.room sign j).domain →
      (old.family.test q).ordinary.value z ∈ Q.ordinary.larger) →
    OrdinaryRoomFits Out (R.withRoom Q.ordinary) Q → BackgroundRoomFits Out (R.withRoom Q.ordinary) Q →
    ∃ W, Nonempty (PreparedCofinalAnalyticRebaseReply growth base old Q W)

/-- The exact analytic histories of the prepared reply admit the later
common start without changing the native projection. All sufficiently
large common shifts retain the same paid measured bounds and certificate. -/
theorem PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains_withSidePower
    {base : V.History → Ctx.availability.History}
    (readHistory : V.History → AnalyticNativeHistory (K := Out) Ctx growth)
    (stateRead : ∀ h, V.state h = (readHistory h).state)
    (baseRead : ∀ h, base h = (readHistory h).native)
    (store : ∀ (old : V.History) (h : AnalyticNativeHistory (K := Out) Ctx growth), h.native = (readHistory old).native →
      h.state.request = (readHistory old).state.request →
      (h.state.family.test ()).geometry.sidePower = ((readHistory old).state.family.test ()).geometry.sidePower →
      ∃ stored : V.History,
        V.state stored = h.state ∧ base stored = h.native)
    (prepare : PreparedCofinalAnalyticRebaseReplies growth base) :
    RebaseWithRoomInclusions V rate growth (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth)
      True := by
  intro R old certified Q later held range fit background
  obtain ⟨W, ⟨P⟩⟩ := prepare R old certified Q later held range fit background
  obtain ⟨allowance, _, delay⟩ := Hilbert16.CleanRoom.ResponseAtTargets.exists_common_reply_shift P.response P.numerical P.targets P.forward
  have common : ∃ c : ℝ, ∀ q, (P.reply.family.test q).workingAnchor ≤ (old.family.test q).workingAnchor + c := by
    refine ⟨P.delay + allowance, fun q => ?_⟩
    rw [P.onReply]
    linarith [delay allowance le_rfl q, P.anchors q]
  have exactStore {start anchor : ℕ → ℝ}
      (cut : PacketFamilyStartRestriction P.reply.family P.reply.evaluation P.reply.bounds start anchor)
      (laterStart : ∀ q, (P.reply.family.test q).geometry.commonStart ≤ start q)
      (laterAnchor : ∀ q, (P.reply.family.test q).workingAnchor ≤ anchor q)
      (_backstep : ∀ q, start q = anchor q - W.backstep) :
      ∃ history : ℕ → V.History,
        (∀ q, base (history q) = base (P.reply.history q)) ∧
        ∀ q, V.state (history q) = ⟨W, cut.controlled.family.reindex (fun _ => q), fun _ => cut.evaluation q,
          cut.differentiated.bounds.reindex (fun _ => q)⟩ := by
    let history q := readHistory (P.reply.history q)
    have matched (q : ℕ) : (history q).state.request = W ∧
        HEq ((history q).state.family.test ()) (P.reply.family.test q) ∧
        ((history q).state.evaluation ()).lift = (P.reply.evaluation q).lift := by
      change (readHistory (P.reply.history q)).state.request = W ∧ _
      rw [← stateRead (P.reply.history q)]
      exact ⟨P.reply.request q, P.reply.tests q, P.reply.lifts q⟩
    obtain ⟨moved, movedRead⟩ := analyticHistories_on_startRestriction cut laterStart laterAnchor history matched P.workingGrowth
    have sidePower (q : ℕ) :
        ((moved q).state.family.test ()).geometry.sidePower = ((history q).state.family.test ()).geometry.sidePower := by
      have priorPower : (P.reply.family.test q).geometry.sidePower = ((history q).state.family.test ()).geometry.sidePower :=
        state_read (matched q).1 (matched q).2.1
          (fun _ T => (P.reply.family.test q).geometry.sidePower = T.geometry.sidePower) rfl
      rw [(movedRead q).2]
      exact ((cut.controlled.tests q).sidePower).trans priorPower
    choose stored stateEq nativeEq using fun q => store (P.reply.history q) (moved q) (movedRead q).1
      ((congrArg PacketPathState.request (movedRead q).2).trans (matched q).1.symm) (sidePower q)
    exact ⟨stored, fun q => (nativeEq q).trans ((movedRead q).1.trans (baseRead (P.reply.history q)).symm),
      fun q => (stateEq q).trans (movedRead q).2⟩
  obtain ⟨minShift, nonnegative, backstep, moved⟩ :=
    selectedSuccessors_from_fixed_reply_with_certificate base growth old P.reply
      (fun S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth) P.certificate.2
      (fun S => UniformForwardAnchorProduction.CofinalTransportCertificate.of_projected_threshold
        Ctx.uniform_forward_anchors base P.certificate)
      P.grows common P.path P.lifts P.joins P.expressions P.clock P.phase exactStore
  refine ⟨W, P.refines, P.extension, P.fit, P.retained, P.collar, minShift, nonnegative, backstep, fun shift allowed => ?_⟩
  obtain ⟨S, exactStates, floor, successor, names, clock, phase, certified, labels, domains⟩ := moved shift allowed
  refine ⟨S, exactStates, floor, successor, names, clock, phase, certified, labels, fun _ i sign j z hz => ?_⟩
  apply P.rooms i sign j z (domains.domains i sign j hz)
  have starts : (old.family.test i).geometry.commonStart ≤ (S.family.test i).geometry.commonStart := by
    rw [(old.family.test i).geometry_backstep, (S.family.test i).geometry_backstep, (successor i).2.1]
    linarith
  rw [(old.family.test i).geometry.common_start sign j]
  have past := hz.1
  rw [(S.family.test i).geometry.common_start sign j] at past
  exact starts.trans_lt past

/-- Register the later starts of the prepared reply on its retained native histories. -/
theorem PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains
    {base : V.History → Ctx.availability.History}
    (readHistory : V.History → AnalyticNativeHistory (K := Out) Ctx growth)
    (stateRead : ∀ h, V.state h = (readHistory h).state)
    (baseRead : ∀ h, base h = (readHistory h).native)
    (store : ∀ (old : V.History) (h : AnalyticNativeHistory (K := Out) Ctx growth), h.native = (readHistory old).native →
      h.state.request = (readHistory old).state.request → ∃ stored : V.History,
        V.state stored = h.state ∧ base stored = h.native)
    (prepare : PreparedCofinalAnalyticRebaseReplies growth base) :
    RebaseWithRoomInclusions V rate growth (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth)
      True :=
  PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains_withSidePower growth readHistory stateRead baseRead
    (fun old h native request _ => store old h native request) prepare

#print axioms PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains_withSidePower
#print axioms PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains

end Hilbert16.CleanRoom.JointGrowth
