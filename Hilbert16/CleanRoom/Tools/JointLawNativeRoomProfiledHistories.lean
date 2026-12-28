import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideNativeAnchors
import Hilbert16.RequestRooms.AngularRooms
/-! # Profiled measured histories on the selected native anchor room -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Set
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} (Ctx : PacketData C) (carried : CarriedHistories Ctx Ctx.availability)
  (plan : ∀ R, PlannedPacketRequest Out R) (growth : PacketRequest m n k b → ℝ)

include carried

local notation "fitted" => fun R => planOnNativeAnchorRoom (plan R) Ctx

/-- The selected native context anchor plan already sees precisely the
output's chosen smaller box and a spare backward range. Start with its
actual profiled anchors and native histories, take the common inward
angular side in the output request, and use the measured output reply.
The resulting initial states retain their actual native histories and
fixed nominal growth. Source: 02-flags.tex:581–630;
03-separation.tex:91–112,142–147,1211–1287,1335–1392;
04-calculus.tex:34–77,95–158,223–241,717–785. -/
theorem profiledHistoriesOnNativeRoom_with_requests
    (replies : CarriedWorkingReplies Ctx.carrier (fitted) growth)
    (R : PacketRequest m n k b)
    (T : PacketTargets Out ((fitted) R).working)
    (contextTargets : PacketTargets C ((fitted) R).working)
    (point : T.point = contextTargets.point)
    (band : T.firstBand = contextTargets.firstBand)
    (lifts : T.lift = contextTargets.lift)
    (flags : ∀ {S : PacketTest F n b ((fitted) R).working}, PacketFlagEvaluation C S → PacketFlagEvaluation Out S)
    (sameLift : ∀ {S : PacketTest F n b ((fitted) R).working} (E : PacketFlagEvaluation C S), (flags E).lift = E.lift)
    (rates : ∀ e ∈ ((fitted) R).comparisons, RateGapExpression e)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (affine : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : AnalyticProfiledHistories Ctx (fitted) growth R T M, ∀ q,
      (Ctx.availability.state (I.history q).native).request = (Ctx.plan (nativeAnchorDemand (plan R).working)).working := by
  let nativeRequest := nativeAnchorDemand (plan R).working
  let native : PacketTargets C (Ctx.plan nativeRequest).working := {
    contextTargets with ordinary_range := contextTargets.ordinary_range }
  have nativeAffine : ∀ q, OrdinaryConstraint b M (fun j => (native.point q (Fin.castAdd k j) : ℂ)) := by
    change ∀ q, OrdinaryConstraint b M (fun j => (contextTargets.point q (Fin.castAdd k j) : ℂ))
    rw [← point]
    exact affine
  obtain ⟨I, ⟨profile⟩, ordinary, _, ⟨geometry⟩, forward, rate, _, history, read⟩ :=
    Ctx.uniform_forward_anchors.subspace_produce d M nativeRequest native nativeAffine
  have fit : ((fitted) R).working.Refines (Ctx.plan nativeRequest).working :=
    (planOnNativeAnchorRoom_controls (plan R) Ctx).2.1
  have width : ((fitted) R).working.backstep + 2 ≤ (Ctx.plan nativeRequest).working.backstep :=
    (planOnNativeAnchorRoom_controls (plan R) Ctx).2.2.2.1
  have nonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨C.firstBand, Finset.mem_univ _⟩
  let eps := Finset.univ.inf' nonempty geometry.epsilon
  have epsPositive : 0 < eps := (Finset.lt_inf'_iff nonempty).mpr fun j _ => geometry.epsilon_positive j
  have epsSmall j : eps ≤ geometry.epsilon j := Finset.inf'_le geometry.epsilon (Finset.mem_univ j)
  obtain ⟨i₀, Jctx, _, angular, powers, ⟨profileCtx⟩, ⟨geometryCtx⟩, forwardCtx, rateCtx, ordinaryCtx, contour⟩ :=
    nativeAnchorsOnRaisedCommonSides (targets' := contextTargets) I fit width rfl rfl rfl profile geometry forward
      epsPositive epsSmall rate M ordinary
  let seed := fun q => flags (Jctx.evaluation q).flag
  have held : Ctx.carrier.Carries Jctx.family := carried.carries_family history (fun q => (read q).1)
    (fun q => (read q).2.1) (fun q => q + i₀) (fun q => (contour q).1) (fun q => (contour q).2.2.1)
    (fun q => (powers q).le) (profiledAnchor_ordinaryTaylor Jctx profileCtx)
  obtain ⟨O, _, keepsO, grows, H, far, ready, _⟩ := replies R ℕ Jctx.family angular held seed
  have seedMarks (q : ℕ) : (seed q).lift = (Jctx.evaluation q).lift := sameLift (Jctx.evaluation q).flag
  have seedLifts (q : ℕ) (sign : Bool) : (seed q).lift sign T.firstBand = T.lift (Jctx.subsequence q) := by
    rw [seedMarks q, band, lifts]
    exact Jctx.anchor_lift q sign
  obtain ⟨i₁, J, bounds, _, path, _, marks, ⟨profileJ⟩, ordinaryJ, ⟨geometryJ⟩, forwardJ, rateJ, growsJ⟩ :=
    profiledAnchorsFromReadyReply (target := T) (outputNames := ((fitted) R).comparisons) (flags := seed)
      Jctx point profileCtx geometryCtx forwardCtx rates O seedLifts seedMarks keepsO far ready rateCtx M
      ordinaryCtx growth grows
  have start (q : ℕ) : (J.family.test q).geometry.commonStart = (Jctx.family.test (q + i₁)).geometry.commonStart := by
    rw [(J.family.test q).geometry_backstep, (path q).2, (Jctx.family.test (q + i₁)).geometry_backstep]
  let linked (q : ℕ) : AnalyticNativeHistory (K := Out) Ctx growth := {
    state := polynomialAnchorState J bounds q
    native := history (q + i₁ + i₀)
    origin := by
      have measured : PolynomialStateOnContext (polynomialAnchorState J bounds q) (Jctx.family.test (q + i₁))
          (Jctx.evaluation (q + i₁)).lift :=
        ⟨(path q).1, (path q).2.ge, (start q).ge, marks.lifts q, marks.angles q,
          fun sign j u past => marks.good q sign j u past (start q ▸ past)⟩
      obtain ⟨same, anchor, origin, mark, angles, good⟩ := contour (q + i₁)
      have onNative := measured.of_context_readback same anchor.ge origin mark (congrFun angles) good
      have nativeRead := read (q + i₁ + i₀)
      exact polynomialStateOnContext_of_heq nativeRead.1 nativeRead.2.1 nativeRead.2.2.1 onNative
    growth := fun L paid => (growsJ L paid).2 q }
  exact ⟨⟨J, bounds, profileJ, geometryJ, forwardJ, rateJ, ordinaryJ, fun L paid => (growsJ L paid).1,
    linked, fun _ => rfl⟩, fun q => (read (q + i₁ + i₀)).1⟩

#print axioms profiledHistoriesOnNativeRoom_with_requests
end Hilbert16.CleanRoom.JointGrowth
