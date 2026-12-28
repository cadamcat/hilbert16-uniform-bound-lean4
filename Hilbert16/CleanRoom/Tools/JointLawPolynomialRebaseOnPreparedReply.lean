import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCofinalReplyShift
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # The polynomial rebase on one prepared later reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PacketCalculus

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q W : PacketRequest m n k b}
  {Y : Fin v → FrameAtom C} {D : DatumFamily Y}
  {X : PacketTuple C s} {p : PacketPolynomial s} {context : Fin v} {input : Fin s → Fin v}
  {Ctx : PacketData C}
  {plan : ∀ Q, PlannedPacketRequest (framePolyCore X p) Q}
  {V : PacketAvailability (framePolyCore X p) plan}

local notation "rate" => Ctx.uniform_forward_anchors.rateConstant
local notation "growth" => polynomialGrowth X p D context input

/-- A single later polynomial reply pays the new finite ordinary domains
and retains the earlier paths and joins. The reply and its selected
histories are fixed before the final common successor shift.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392.
04-calculus.tex:34–77,95–122,245–313. -/
structure PreparedCofinalPolynomialRebaseReply (base : V.History → Ctx.availability.History)
    (old : SelectedHistoryFamily V rate R) (Q W : PacketRequest m n k b) where
  refines : Q.Refines W
  extension : LaterRequestExtension R W
  fit : OrdinaryRoomFits (framePolyCore X p) (R.withRoom Q.ordinary) W
  retained : W.retainedJoins = Q.retainedJoins
  collar : Q.collarWindowConstant ≤ W.collarWindowConstant
  inputFamily : ControlledPacketTests F b W ℕ
  seed : ∀ i, PacketFlagEvaluation (framePolyCore X p) (inputFamily.test i)
  response : FlagPacketResponse inputFamily seed
  reply : SelectedHistoryFamily V rate W
  onReply : reply.family = response.family
  certificate : Ctx.uniform_forward_anchors.CofinalTransportCertificate base reply growth
  grows : reply.GrowthAt Q growth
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
  store : ∀ {start anchor : ℕ → ℝ}
    (cut : PacketFamilyStartRestriction reply.family reply.evaluation reply.bounds start anchor),
    (∀ q, (reply.family.test q).geometry.commonStart ≤ start q) →
    (∀ q, (reply.family.test q).workingAnchor ≤ anchor q) → (∀ q, start q = anchor q - W.backstep) →
    ∃ history : ℕ → V.History,
      (∀ q, base (history q) = base (reply.history q)) ∧
      ∀ q, V.state (history q) = ⟨W, cut.controlled.family.reindex (fun _ => q), fun _ => cut.evaluation q,
        cut.differentiated.bounds.reindex (fun _ => q)⟩

/-- Prepare one actual response to each compatible later request and
each certified polynomial family. The range hypothesis refers to the
earlier output family's actual rooms.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287.
04-calculus.tex:34–77,95–122,245–313. -/
def PreparedCofinalPolynomialRebaseReplies (base : V.History → Ctx.availability.History) : Prop :=
  ∀ (R : PacketRequest m n k b) (old : SelectedHistoryFamily V rate R),
    Ctx.uniform_forward_anchors.CofinalTransportCertificate base old growth →
    ∀ (Q : PacketRequest m n k b), LaterRequestExtension R Q →
    (∀ q sign (j : Fin m) z, z ∈ ((old.family.test q).geometry.room sign j).domain →
      (old.family.test q).ordinary.value z ∈ Q.ordinary.larger) →
    OrdinaryRoomFits (framePolyCore X p) (R.withRoom Q.ordinary) Q →
    ∃ W, Nonempty (PreparedCofinalPolynomialRebaseReply (D := D) (context := context) (input := input) base old Q W)

theorem PreparedCofinalPolynomialRebaseReplies.rebaseWithDomains
    {base : V.History → Ctx.availability.History}
    (prepare : PreparedCofinalPolynomialRebaseReplies (D := D) (context := context) (input := input) base) :
    RebaseWithRoomInclusions V rate growth (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth)
      True := by
  intro R old certified Q later _ range fit _
  obtain ⟨W, ⟨P⟩⟩ := prepare R old certified Q later range fit
  obtain ⟨minShift, nonnegative, backstep, moved⟩ :=
    polynomialCofinalSuccessors_from_reply base old P.reply P.certificate P.grows P.response P.onReply P.numerical
      P.targets P.forward P.delay P.anchors P.path P.lifts P.joins P.expressions P.clock P.phase P.store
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

theorem _root_.Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions
    {K : PacketCore Tag F n b} {plans : ∀ R, PlannedPacketRequest K R}
    {A : PacketAvailability K plans} {U : UniformForwardAnchorProduction K plans A}
    (ready : RebaseWithRoomInclusions A U.rateConstant U.growthBound U.certified True) :
    CertifiedFamilyRebaseDomains U := by
  intro R old certified Q later held range fit background
  obtain ⟨W, refines, extension, domains, joins, collar, minShift, nonnegative, backstep, moved⟩ :=
    ready R old certified Q later held range fit background
  refine ⟨W, refines, extension, domains, joins, collar, minShift, nonnegative, backstep, fun shift allowed => ?_⟩
  obtain ⟨S, exactStates, floor, successor, names, clock, phase, certified, labels, rooms⟩ := moved shift allowed
  exact ⟨S, exactStates, floor, successor, names, clock, phase, certified, labels, rooms True.intro⟩

#print axioms PreparedCofinalPolynomialRebaseReplies.rebaseWithDomains
#print axioms CertifiedFamilyRebaseDomains.of_rebaseWithRoomInclusions

end Hilbert16.CleanRoom.JointGrowth
