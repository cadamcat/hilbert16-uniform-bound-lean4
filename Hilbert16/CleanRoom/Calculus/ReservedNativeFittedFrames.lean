import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedSelectedMemberPlans
import Hilbert16.CleanRoom.Calculus.ReservedWindowFittedFloorDatumKeepsAdmission
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseSelection
import Hilbert16.CleanRoom.Calculus.RetainedWordListReframe
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedPreparedListReframe
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # The prepared frames of the selected native member plans -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Cleanup Hilbert16.OneRateLayers.PathSupply
open Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

/-- Fit each native plan on the same prepared list, its selected occurrence
and its actual earlier reserve. The restricted chart keeps the original
plan, the native path supply and the marked working geometry.
Source: `03-separation.tex:91–112,1236–1299`; `04-calculus.tex:42–77,223–241,494–537`. -/
theorem PreparedListAnswers.exists_nativeFittedFrame
    (S : PreparedListAnswers V L G) (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (carrier : Ctx.carrier = V.carrier) (carried : CarriedHistories Ctx Ctx.availability)
    (select : ∀ R, CommonPreparedAnswer S R)
    (phase : ∀ R, [] ∈ (select R).working.derivatives)
    (within : ∀ R, (select R).working.ordinary.larger ⊆ near)
    (order : ∀ R, 10 ≤ (select R).working.taylorOrder)
    (e : Fin v) (cut : PacketRestriction C (L e).core) (free : (L e).core.freeDomain = C.freeDomain)
    (service : RoomService (V.restrict cut) near)
    (ceiling : ∀ R j, (select R).working.maximumJoinEpsilon j ≤ service.ceiling 0 j)
    (base : PacketData (L e).core) (receipts : DatumReceipts base)
    (growth : base.uniform_forward_anchors.growthBound = G e)
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (plans : base.plan = (preparedMemberSetupWithReserveFloor S shape carrier carried select
      (fun R => S.reserve (select R).answer + Ctx.familyReserve R) e).plan) :
    ∃ (frame : PreparedWindowWordFrame (L e).core (G e)),
      frame.chart = V.restrict cut ∧ frame.near = near ∧
      HEq frame.answers ((((S.onRestrictedBase cut free).scalar shape (X := (V.restrict cut).carrier) rfl e).below
        (service.ceiling 0)).withReservedPhaseWord).withReserveFloor ∧
      frame.datum.plan = base.plan ∧ frame.datum.carrier = base.carrier ∧
      frame.datum.familyReserve = base.familyReserve ∧ DatumReceipts frame.datum := by
  let floor (R : PacketRequest m n k b) := S.reserve (select R).answer + Ctx.familyReserve R
  let setup := preparedMemberSetupWithReserveFloor S shape carrier carried select floor e
  let chart := V.restrict cut
  let listed := S.onRestrictedBase cut free
  let scalar := listed.scalar shape (X := chart.carrier) rfl e
  let original (R : PacketRequest m n k b) : scalar.Answer := (select R).scalar S shape carrier e
  have work (R : PacketRequest m n k b) : scalar.working (original R) = (select R).working :=
    (select R).working_scalar S shape carrier e
  have pay (R : PacketRequest m n k b) : PaysFiniteRequest R (scalar.working (original R)) :=
    (work R).symm ▸ (select R).paid
  have fit (R : PacketRequest m n k b) : (scalar.working (original R)).Refines (base.plan R).working := by
    rw [plans, ← show (setup.answerPlan R).working = scalar.working (original R) from rfl]
    exact (planOnReservedNativeAnchorRoom_controls (setup.answerPlan R) Ctx
      (setup.reserve R) (setup.reserve_nonnegative R)).1
  have smaller (R : PacketRequest m n k b) :=
    (fit R).2.2.2.2.2.2.2.2.2.2.2.1
  have larger (R : PacketRequest m n k b) :=
    (fit R).2.2.2.2.2.2.2.2.2.2.2.2.1
  have fitted (R : PacketRequest m n k b) :
      (base.plan R) = { (scalar.cuts (original R)).plan (pay R) with
        working := (scalar.working (original R)).withRoom (base.plan R).working.ordinary
        refines := (pay R).refines.trans (refines_requestWithRoom (scalar.working (original R)).refines_refl
          (scalar.working (original R)).ordinary (base.plan R).working.ordinary (smaller R) (larger R)) } := by
    suffices eq : ∀ small large, (base.plan R) = { (scalar.cuts (original R)).plan (pay R) with
      working := (scalar.working (original R)).withRoom (base.plan R).working.ordinary
      refines := (pay R).refines.trans (refines_requestWithRoom (scalar.working (original R)).refines_refl
        (scalar.working (original R)).ordinary (base.plan R).working.ordinary small large) } from
      eq (smaller R) (larger R)
    rw [plans]
    intro _ _
    rfl
  have sameWork (R : PacketRequest m n k b) :
      (base.plan R).working = (select R).working.withRoom (base.plan R).working.ordinary :=
    (congrArg (fun p : PlannedPacketRequest (L e).core R => p.working) (fitted R)).trans
      (congrArg (fun Q => Q.withRoom (base.plan R).working.ordinary) (work R))
  have inNear (R : PacketRequest m n k b) : (base.plan R).working.ordinary.larger ⊆ near := by
    exact (larger R).trans ((work R).symm ▸ within R)
  have ten (R : PacketRequest m n k b) : 10 ≤ (base.plan R).working.taylorOrder := by
    rw [sameWork R]
    exact order R
  have cap (R : PacketRequest m n k b) (j : Fin m) :
      (base.plan R).working.maximumJoinEpsilon j ≤ service.ceiling 0 j := by
    rw [sameWork R]
    exact ceiling R j
  have phaseAt (R : PacketRequest m n k b) : [] ∈ (base.plan R).working.derivatives := by
    rw [sameWork R]
    exact phase R
  have enough (R : PacketRequest m n k b) : scalar.reserve (original R) ≤ floor R := by
    change S.reserve (select R).answer ≤ S.reserve (select R).answer + Ctx.familyReserve R
    linarith [Ctx.familyReserve_nonnegative R]
  obtain ⟨frame, onChart, room, answers, _, plan, carry, reserve, _, _, _, continuation⟩ :=
    listed.exists_preparedWindowWordFrame_onFittedDatum_withReserveFloor shape e rfl service base original pay
      smaller larger fitted inNear ten cap phaseAt floor enough base.regime window backgrounds growth
  obtain ⟨originalSupply⟩ := receipts.1
  obtain ⟨_, live, _, _, _⟩ := continuation originalSupply receipts.2.2.2.2
  exact ⟨frame, onChart, room, answers, eq_of_heq plan, eq_of_heq carry, reserve, live⟩

#print axioms PreparedListAnswers.exists_nativeFittedFrame

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
