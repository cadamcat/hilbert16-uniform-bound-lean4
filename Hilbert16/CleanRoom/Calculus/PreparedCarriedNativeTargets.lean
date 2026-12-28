import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # The aimed and probe families of carried native histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

local notation "supply" => S.nativeBoundedStates.availability
local notation "rate" => Ctx.uniform_forward_anchors.rateConstant

/-- The selected native families keep the certificate of their cofinal context histories. -/
def nativeBoundedCertified (R : PacketRequest m n k b) (A : SelectedHistoryFamily supply rate R) : Prop :=
  Ctx.uniform_forward_anchors.CofinalTransportCertificate S.nativeBoundedBase A growth

/-- Store the aimed families on the bounded histories at the native working room. -/
theorem nativeBoundedAimed : CertifiedAimedGrowthClause supply rate growth S.nativeBoundedCertified := by
  refine analyticAimedOnReservedNativeRoom_with_nativeSidePower Ctx S.carried S.answerPlan
    growth S.reserve S.reserve_nonnegative S.replies S.nativeTargets (fun _ _ => rfl) (fun _ _ => rfl)
    S.same.firstBand (fun _ {_} E => S.same.flag E) (fun _ {_} _ => rfl) S.nativeBoundedBase ?_
  intro R h request native power
  obtain ⟨a, working, _⟩ := S.plan_working R
  have fit := (refines_replyReference (S.plan R).working (S.reserve_nonnegative R)).trans
    (planOnReservedNativeAnchorRoom_controls (S.answerPlan R) Ctx (S.reserve R) (S.reserve_nonnegative R)).2.1
  obtain ⟨saved, state, linked⟩ := PreparedAnsweredSetup.stored a h (request.trans working.symm)
    (by rw [working, native]; exact ControlFit.of_refines fit)
    (by rw [working, native]; exact Ctx.availability.initial_joins (S.native R))
  have bounds : saved.NativeBounds := by
    refine ⟨?_, fun t here => ?_⟩
    · rw [state, linked]
      exact power
    · rw [state, request] at here
      exact Ctx.ordinary_room (S.native R) t here
  exact ⟨⟨saved, bounds⟩, state, linked⟩

/-- Store the selected probes with their native side powers and local ordinary boxes. -/
theorem nativeBoundedProbes (K : Set (ComplexSpace n)) (compact : IsCompact K)
    (near : K ∈ nhds (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause supply rate growth S.nativeBoundedCertified K := by
  refine analyticProbesOnReservedNativeRoom_with_nativeBounds Ctx S.carried S.answerPlan growth S.reserve
    S.reserve_nonnegative S.same S.joins S.answerReplies S.shape (fun E => S.same.flag E) (fun _ => rfl)
    S.nativeBoundedBase ?_ K compact near
  intro R O small large h request fit joins power box
  obtain ⟨a, working, _⟩ := S.rooms (S.first R) O small large
  have actual : h.state.request = P.working a := request.trans working.symm
  obtain ⟨saved, state, linked⟩ := PreparedAnsweredSetup.stored a h actual
    (actual ▸ ControlFit.of_refines fit) (actual ▸ joins)
  have bounds : saved.NativeBounds := by
    unfold PreparedAnsweredHistory.NativeBounds
    rw [state, linked]
    exact ⟨power, box⟩
  exact ⟨⟨saved, bounds⟩, state, linked⟩

#print axioms nativeBoundedAimed
#print axioms nativeBoundedProbes

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
