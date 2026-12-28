import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledLabelSeed
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.RequestRooms.AngularRooms
/-! # The initial anchor plan at a scheduled occurrence

After choosing the scalar answer and its reserve, take the native
chart's ordinary room for the earlier admission. No demand at an
already chosen join is needed to select this plan.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out K : PacketCore Tag F n b} {carrier : FamilyCarrier K}
  {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ} {growth : PacketRequest m n k b → ℝ}

/-- Select all first replies of this occurrence on a given open germ. -/
structure ScheduledAnchorPlan (P : ScheduledScalarData carrier Out growth) (near : Set (ComplexSpace n)) where
  shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q
  first : PacketRequest m n k b → P.Answer
  paid : ∀ R, PaysFiniteRequest R (P.working (first R))
  joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins
  within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near

theorem PreparedListAnswerData.cappedAnchorPlan (S : PreparedListAnswerData V L G)
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower)
    {near : Set (ComplexSpace n)} (area : RealNeighbourhood chart.chart near)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    let original := S.scheduledScalar shape e
    let scalar := original.withCarrier chart.carrier room background power
    let P := scalar.withAngularCap (shape e) cap positive
    ∃ B : ScheduledAnchorPlan P near, ∀ R j, (P.working (B.first R)).maximumJoinEpsilon j ≤ cap j := by
  let original := S.scheduledScalar shape e
  choose first paid joins within _order using fun R =>
    S.exists_finiteScalarSeed initial shape e R area.opened area.contains
  exact ⟨⟨shape e, first, fun R => (paid R).trans ((original.working (first R)).pays_lowerAngles cap positive),
    joins, within⟩, fun R j => (original.working (first R)).lowerAngles_below cap positive j⟩

namespace ScheduledAnchorPlan

variable {near : Set (ComplexSpace n)} {P : ScheduledScalarData carrier Out growth}
  (B : ScheduledAnchorPlan P near) (ctx : PacketData C)

def firstPlan (R : PacketRequest m n k b) : PlannedPacketRequest Out R := (P.cuts (B.first R)).plan (B.paid R)

abbrev reserve (R : PacketRequest m n k b) := P.reserve (B.first R)

theorem reserve_nonnegative (R : PacketRequest m n k b) : 0 ≤ B.reserve R := P.reserve_nonnegative (B.first R)

def plan (R : PacketRequest m n k b) : PlannedPacketRequest Out R :=
  planOnReservedNativeAnchorRoom (B.firstPlan R) ctx (B.reserve R) (B.reserve_nonnegative R)

abbrev native (R : PacketRequest m n k b) : PacketRequest m n k b :=
  reservedNativeAnchorDemand (B.firstPlan R) (B.reserve R) (B.reserve_nonnegative R)

theorem plan_joins (R : PacketRequest m n k b) : (B.plan ctx R).working.retainedJoins = R.retainedJoins :=
  B.joins R

theorem ordinary (R : PacketRequest m n k b) (t : Space n)
    (inside : (fun j => (t j : ℂ)) ∈ (B.plan ctx R).working.ordinary.larger) :
    t ∈ C.ordinaryDomain ∧ t ∈ Out.ordinaryDomain := by
  have fit := (planOnReservedNativeAnchorRoom_controls (B.firstPlan R) ctx (B.reserve R) (B.reserve_nonnegative R)).1
  exact ⟨ctx.ordinary_room (B.native R) t inside, P.ordinary (B.first R) t (fit.exceptAngles.larger inside)⟩

theorem firstReplies : CarriedReservedWorkingReplies carrier B.firstPlan B.reserve B.reserve_nonnegative growth := by
  intro R ι A angular carried
  dsimp only
  intro seed
  obtain ⟨O, _, _, same, cuts, grows, far, common, targets, losses⟩ :=
    P.reply (B.first R) ι A angular carried seed
  exact ⟨O, cuts, O.keepsJoins_of_family_eq same, grows, far, common, targets, losses⟩

theorem nativeReplies (room : ctx.carrier.room = carrier.room)
    (background : ctx.carrier.background = carrier.background)
    (power : ctx.carrier.sidePower = carrier.sidePower) :
    CarriedReservedWorkingReplies ctx.carrier (B.plan ctx) B.reserve B.reserve_nonnegative growth := by
  intro R
  have fit := (planOnReservedNativeAnchorRoom_controls (B.firstPlan R) ctx (B.reserve R) (B.reserve_nonnegative R)).1
  apply reservedWorkingReply_inOrdinaryRoom (Ctx := ctx) (B.firstPlan R) (B.plan ctx R).working.ordinary
    fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.exceptAngles.larger
    (B.reserve R) (B.reserve_nonnegative R) B.shape
  intro ι A angular carried
  apply B.firstReplies R ι A angular
  change CarriedFamily carrier.room carrier.background carrier.sidePower A
  rw [← room, ← background, ← power]
  exact carried

end ScheduledAnchorPlan

#print axioms PreparedListAnswerData.cappedAnchorPlan
#print axioms ScheduledAnchorPlan.ordinary
#print axioms ScheduledAnchorPlan.nativeReplies

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
