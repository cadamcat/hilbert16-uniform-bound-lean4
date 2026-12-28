import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeTargets
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RequestRooms.AngularRooms
/-! # Availability of the bounded initial and probe states

Use the old native certificates through the actual history projection.
The same initial plans supply the affine probes and aimed targets.
Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1354`;
`04-calculus.tex:34–77,223–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out K : PacketCore Tag F n b} {carrier : FamilyCarrier K}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth}

/-- The single-path obligation of the bounded state space. -/
def ScheduledNativeState.Continues (ctx : PacketData C) (P : ScheduledScalarData carrier Out growth) : Prop :=
  ∀ (h : ScheduledNativeState ctx P) R, LaterRequestExtension h.state.request R → HeldDemandsKept h.state.request R →
    ∃ t : ScheduledNativeState ctx P, PathContinuationBase h.state R t.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ∀ z ∈ ((t.state.family.test ()).geometry.room sign j).collar,
          ((h.state.family.test ()).geometry.room sign j).start < z.re →
          z ∈ ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ t.state.request.collarWindowConstant

namespace ScheduledNativePlan

variable (B : ScheduledNativePlan ctx P near) (advance : ScheduledNativeState.Continues ctx P)

def states : PolynomialHistoryStates B.fitted growth where
  History := ScheduledNativeState ctx P
  state h := h.state
  planned_joins := B.plan_joins ctx
  next := advance
  through R T := by
    obtain ⟨I, history, states, _⟩ := B.anchors R T 0 Fin.elim0 fun _ j => Fin.elim0 j
    exact ⟨I.anchors, I.bounds, history, states⟩
  state_growth h := h.growth

abbrev supply := (B.states advance).availability

def base (h : (B.supply advance).History) : ctx.availability.History := h.native

def certified (R : PacketRequest m n k b)
    (A : SelectedHistoryFamily (B.supply advance) ctx.uniform_forward_anchors.rateConstant R) : Prop :=
  ctx.uniform_forward_anchors.CofinalTransportCertificate (B.base advance) A growth

def nativeTargets (R : PacketRequest m n k b) (T : PacketTargets Out (B.fitted R).working) :
    PacketTargets C (ctx.plan (B.native R)).working :=
  { B.targets R T with ordinary_range := (B.targets R T).ordinary_range }

theorem aimed :
    CertifiedAimedGrowthClause (B.supply advance) ctx.uniform_forward_anchors.rateConstant growth
      (B.certified advance) :=
  analyticAimedOnReservedNativeRoom_with_nativeSidePower ctx B.carried B.firstPlan growth B.reserve
    B.reserve_nonnegative B.replies B.nativeTargets (fun _ _ => rfl) (fun _ _ => rfl)
    B.same.firstBand (fun _ {_} E => B.same.flag E) (fun _ {_} _ => rfl) (B.base advance) B.stored

theorem firstOnContext :
    CarriedReservedWorkingReplies ctx.carrier B.firstPlan B.reserve B.reserve_nonnegative growth := by
  intro R ι A angular carried
  apply B.firstReplies R ι A angular
  change CarriedFamily carrier.room carrier.background carrier.sidePower A
  rw [← B.room, ← B.background, ← B.power]
  exact carried

theorem probes (U : Set (ComplexSpace n)) (compact : IsCompact U) (area : U ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause (B.supply advance) ctx.uniform_forward_anchors.rateConstant growth
      (B.certified advance) U := by
  refine analyticProbesOnReservedNativeRoom_with_nativeBounds ctx B.carried B.firstPlan growth B.reserve
    B.reserve_nonnegative B.same B.joins B.firstOnContext B.shape (fun E => B.same.flag E) (fun _ => rfl)
    (B.base advance) ?_ U compact area
  intro R O small large h request fit joins power box
  obtain ⟨a, working, _⟩ := B.rebox (B.first R) O small large
  let stored : ScheduledNativeState ctx P :=
    ⟨h, a, request.trans working.symm, HeldAngleFit.of_controls (ControlFit.of_refines fit), joins, power, box⟩
  exact ⟨stored, rfl, rfl⟩

#print axioms states
#print axioms aimed
#print axioms probes

end ScheduledNativePlan
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
