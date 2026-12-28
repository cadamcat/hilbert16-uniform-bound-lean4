import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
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
import Hilbert16.CleanRoom.Calculus.FiniteFamilyTargets
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawExactCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialReplyHistoryExact
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawReplyCommonShift
import Hilbert16.CleanRoom.Tools.JointLawRetainedCeilingMask
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawSuccessorsFromFixedReply
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Common shifts from an exact cofinal polynomial reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q requested : PacketRequest m n k b}
  {Y : Fin v → FrameAtom C} {D : DatumFamily Y}
  {X : PacketTuple C s} {p : PacketPolynomial s} {context : Fin v} {input : Fin s → Fin v}
  {Ctx : PacketData C}
  {plan : ∀ Q, PlannedPacketRequest (framePolyCore X p) Q}
  {V : PacketAvailability (framePolyCore X p) plan}

local notation "rate" => Ctx.uniform_forward_anchors.rateConstant
local notation "growth" => polynomialGrowth X p D context input

/-- At every sufficiently large common shift, move the exact selected
polynomial reply on its retained paths and preserve its cofinal native
certificate. The reply's original anchors need only be bounded by a
common delay relative to the old output anchors.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–122,245–313. -/
theorem polynomialCofinalSuccessors_from_reply
    (base : V.History → Ctx.availability.History)
    (old : SelectedHistoryFamily V rate R) (reply : SelectedHistoryFamily V rate Q)
    (certificate : Ctx.uniform_forward_anchors.CofinalTransportCertificate base reply growth)
    (grows : reply.GrowthAt requested growth)
    {A : ControlledPacketTests F b Q ℕ} {seed : ∀ i, PacketFlagEvaluation (framePolyCore X p) (A.test i)}
    (O : FlagPacketResponse A seed) (onReply : reply.family = O.family)
    {far : RateThreshold m} (numerical : CommonFar A far) (targets : ResponseAtTargets O far)
    (forward : A.UniformClockFreeThresholds) (initialShift : ℝ)
    (anchors : ∀ q, (A.test q).workingAnchor ≤ (old.family.test q).workingAnchor + initialShift)
    (path : ∀ q, SamePacketPath (old.family.test q) (reply.family.test q))
    (lifts : ∀ q, (reply.evaluation q).lift = (old.evaluation q).lift)
    (joins : ∀ q sign j, j ∈ R.retainedJoins →
      (reply.family.test q).geometry.epsilon j = (old.family.test q).geometry.epsilon j ∧
      (∀ u, ((reply.family.test q).geometry.room sign j).start < u →
        ((old.family.test q).geometry.room sign j).start < u →
        ((reply.family.test q).geometry.room sign j).good u = ((old.family.test q).geometry.room sign j).good u) ∧
      ∀ z ∈ ((reply.family.test q).geometry.room sign j).collar,
        ((old.family.test q).geometry.room sign j).start < z.re →
          z ∈ ((old.family.test q).geometry.room sign j).collar)
    (expressions : ExpressionsKept old.family reply.family)
    (clock : ∃ t ∈ reply.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (phase : UniformHorizontalPhase reply.family)
    (store : ∀ {start anchor : ℕ → ℝ}
      (cut : PacketFamilyStartRestriction reply.family reply.evaluation reply.bounds start anchor),
      (∀ q, (reply.family.test q).geometry.commonStart ≤ start q) →
      (∀ q, (reply.family.test q).workingAnchor ≤ anchor q) → (∀ q, start q = anchor q - Q.backstep) →
      ∃ history : ℕ → V.History,
        (∀ q, base (history q) = base (reply.history q)) ∧
        ∀ q, V.state (history q) = ⟨Q, cut.controlled.family.reindex (fun _ => q), fun _ => cut.evaluation q,
          cut.differentiated.bounds.reindex (fun _ => q)⟩) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ Q.backstep ≤ R.backstep + minShift ∧
      ∀ shift ≥ minShift, ∃ S : SelectedHistoryFamily V rate Q,
        S.Exact ∧ S.StartFloor ∧ old.Successor shift S ∧ ExpressionsKept old.family S.family ∧
        (∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S.family ∧ Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth ∧
        S.GrowthAt requested growth ∧ RoomComparisonReadback reply.family S.family := by
  obtain ⟨allowance, _, delay⟩ := Hilbert16.CleanRoom.ResponseAtTargets.exists_common_reply_shift O numerical targets forward
  have common : ∃ c : ℝ, ∀ q, (reply.family.test q).workingAnchor ≤ (old.family.test q).workingAnchor + c := by
    refine ⟨initialShift + allowance, fun q => ?_⟩
    rw [onReply]
    linarith [delay allowance le_rfl q, anchors q]
  apply selectedSuccessors_from_fixed_reply_with_certificate base growth old reply _ certificate.2 _
    grows common path lifts joins expressions clock phase store
  exact fun T => UniformForwardAnchorProduction.CofinalTransportCertificate.of_projected_threshold
    Ctx.uniform_forward_anchors base certificate

#print axioms polynomialCofinalSuccessors_from_reply

end Hilbert16.CleanRoom.JointGrowth
