import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarLater
import Hilbert16.CleanRoom.Calculus.AngularMarkedScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularNativeScheduleData
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.AngularScheduledScalarSeed
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeMarkReads
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafRootRooms
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Native negative-label schedules on a chart with a common ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)}

set_option maxHeartbeats 6500000 in
/-- When all orders have a common ordinary room and angular ceiling,
the capped scalar answers themselves supply the history datum. The
seed, ancestors and earlier siblings then have the same native store.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:42–77,494–537,662–673`. -/
theorem PreparedListAnswers.certifiedNegativeLabelSchedule_of_commonRoom
    (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower)
    (regime : PacketRegimeWitness (L e).core)
    (order : ℕ) (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (L e).core R,
      PacketCoherence (L e).core order plan)
    (service : RoomService chart near)
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth chart.chart) (jets : ℕ),
        WindowServesRoomsWith chart.chart chart.mark chart.order chart.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn chart.chart near chart.order)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (reachable : reachableRawPrefix (L e).core.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) :
    S.CertifiedNegativeLabelSchedule shape e chart room background power p α := by
  classical
  let C := (L e).core
  let original := S.scalar (X := V.carrier) shape rfl e
  let scalar := original.withCarrier chart.carrier room background power
  let cap := service.ceiling 0
  have cap0 := service.ceiling_positive 0
  have cutoffs (a : scalar.Answer) (ε : Fin m → ℝ) : scalar.PreciseAtWithCutoffs a ε 0 0 :=
    original.withCarrier_cutoffs chart.carrier room background power (S.scalar_cutoffs shape e a ε)
  let P := scalar.withAngularCap (shape e) cutoffs cap cap0
  choose first paid joins within ten using fun R : PacketRequest m n k b =>
    S.exists_finiteScalarSeed shape e R service.neighbourhood.opened service.neighbourhood.contains
  have pays (R : PacketRequest m n k b) : PaysFiniteRequest R (P.working (first R)) :=
    (paid R).trans ((original.working (first R)).pays_lowerAngles cap cap0)
  have below (a : P.Answer) : service.Below (P.admission a) :=
    ⟨max (P.admission a).jetOrder (P.admission a).taylorOrder, le_max_left _ _, le_max_right _ _,
      fun j => (scalar.working a).lowerAngles_below cap cap0 j⟩
  let frame := PreparedWindowWordFrame.ofScalarAnswers P (shape e) first pays joins service regime
    within below window backgrounds ten order (coherent _)
  obtain ⟨ν, neg, prefixEq, hlt⟩ := exists_exponent_of_firstNegative_label (p := p) negative
  have child : (α (Fin.last p.val)) ∈ (C.tree.children sign p (Fin.init α)) := by
    have reached : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt)
        (Fin.snoc (Fin.init α) (α (Fin.last p.val))) := by
      rw [Fin.snoc_init_self]
      exact reachable
    exact ((reachableRawPrefix_snoc_iff C.tree sign p (Fin.init α) (α (Fin.last p.val)) _).mp reached).2
  have earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p) := by
    refine ⟨?_, hlt⟩
    rw [prefixEq]
    cases hs : sign
    · exact Or.inr (by simpa only [hs] using child)
    · exact Or.inl (by simpa only [hs] using child)
  obtain ⟨r, hr, fits⟩ := exists_chainRootFits_room C ν
  let request : PacketRequest m n k b := PacketRequest.empty (concentricRoom b (ρ := r / 4) (by linarith))
  have hit : closure request.ordinary.larger ⊆ Metric.closedBall (Blueprint.complexify b) r := by
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    change Metric.ball (Blueprint.complexify b) (2 * (r / 4)) ⊆ Metric.ball (Blueprint.complexify b) r
    exact Metric.ball_subset_ball (by linarith)
  let seed := first request
  have free : (P.working seed).retainedJoins = ∅ := joins request
  have fit : ChainRootFitsAt C (P.working seed) ν :=
    fits _ ((closure_mono (pays request).refines.exceptAngles.larger).trans hit)
  obtain ⟨schedule⟩ := P.exists_negativeLabelSchedule seed ν fit free p hp (α (Fin.last p.val)) earlier
  obtain ⟨T, jet, taylor, small⟩ := below seed
  obtain ⟨depth, jets, serves⟩ := window T (P.admission seed) jet taylor small
  refine ⟨ν, neg, prefixEq, earlier, near, cap, cap0, seed, schedule, depth, jets,
    service.neighbourhood, within request, backgrounds, free, ?_⟩
  exact PreparedWindowWordFrame.fittedScheduleHistoryStore frame seed schedule serves (within request) (ten request)

#print axioms PreparedListAnswers.certifiedNegativeLabelSchedule_of_commonRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
