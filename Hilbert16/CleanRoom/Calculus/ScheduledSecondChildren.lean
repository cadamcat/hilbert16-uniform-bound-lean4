import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledTrialNegative
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowCommonReservedCleanedSteps
import Hilbert16.CleanRoom.Calculus.WindowCommonReservedSecondTrials
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # The fixed negative children at the second sheet trials

The longer serving places a trial at each selected point of the old
sheet. Its reading cut has exactly the same input, mark and join
cost there. The gap request therefore supplies the deleted jets
independently of the later transition budgets.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:46–77,494–537,839–869,971–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {Q : ChildCut m k b} {R ask : PacketRequest m n k b}
  {D : PacketData K}
  {m₀ : ℕ} {b₀ : Space m₀} {R₀ : PacketRequest m m₀ k b₀}
  {ι : Type} {A : ControlledPacketTests F b₀ R₀ ι}
  {near near' : Set (ComplexSpace n)} {order jets d : ℕ}
  {X : WindowFrameTrials C near' order A} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve} {firstPower power side lead step span : ℝ}

set_option maxHeartbeats 4200000 in
theorem trialChildren_atCommonReserve {longRequest : PacketRequest m n k b}
    (S : WindowFrameServing C mark firstPower longRequest X)
    (short : WindowFrameServing C mark firstPower R X) (fit : R.Refines longRequest)
    (literal : ∀ i, short.actual.test i = (S.actual.test i).weaken fit)
    {replyLead padding : ℝ} {depth : RayDepth C}
    (padding0 : 0 ≤ padding) (enough : Q.reserve ≤ padding)
    (service : WindowServesRoomsAt C mark order power near depth jets
      (Q.working.familyAdmission padding padding0) side lead)
    (weight : side ≤ longRequest.minimumSideWeight) (joins : ∀ j, 4 * longRequest.maximumJoinEpsilon j ≤ Q.working.maximumJoinEpsilon j)
    (jet : jets ≤ longRequest.jetOrder) (taylor : jets ≤ longRequest.taylorOrder)
    (back : longRequest.backstep ≤ (Q.working.familyAdmission padding padding0).backstep)
    (explicit : ∀ i, ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - (longRequest.backstep)))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) {inner : ℝ}
    (less : inner < power) (powerAt : ∀ i, (S.actual.test i).geometry.sidePower ≤ inner)
    (box : X.box ⊆ near) (oldRoom : X.box ⊆ Q.working.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (leadSpan : replyLead < span) (span0 : 0 < span)
    (earlier : ∀ i, (S.actual.test i).geometry.commonStart + (span + padding + step) + 3 < (X.point i).re)
    {rate : ℝ} (reply : ChildJetReply D mark Q ask rate replyLead)
    (carried : ∀ {κ : Type} (U : ControlledPacketTests F b
        (Q.working.familyAdmission (Q.reserve) (Q.nonnegative)) κ),
      ChartCarries C power U → D.carrier.Carries U)
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ ask.derivatives) :
    TrialChildJets short.actual K X.point (fun i => (X.sign i, X.band i)) (fun i => (short.seed i).lift) d rate := by
  obtain ⟨gate, common, κ, pick, Y, U, admitted, hasFloor, starts, inputs, points, cover⟩ :=
    S.exists_second_trials_atCommonReserve D Q padding0 enough service weight joins jet taylor back explicit shape floor less powerAt
      box oldRoom span0 step0 stepLead earlier carried
  let seed (a : κ) : PacketFlagEvaluation K (U.actual.test a) :=
    Seed.onFrame background logarithm (U.seed a) ((U.seed a).lift true C.firstBand)
  obtain ⟨controls, within⟩ :=
    ControlledPacketTests.exists_windowControls U.angular admitted.2.1.tuned hasFloor U.buffers U.taylor
  have marks (a : κ) : (seed a).lift = mark (U.actual.test a).path.freeLog :=
    (U.lifts a).trans (congrArg mark (U.free_log a)).symm
  obtain ⟨O, keeps, M, far, M0, numerical, started, decay⟩ :=
    reply U.actual seed within admitted marks U.threshold_rateGap
  refine ⟨M, ⟨gate.comparisons ++ far.comparisons⟩, M0, common.append numerical, ?_⟩
  intro i sign j next owner _ high target t child neg word length
  obtain ⟨ready, final⟩ := (RateThreshold.ready_append gate far).mp target.2.2
  rw [literal i] at ready final high
  have initial : gate.Ready (S.actual.test i).path (X.point i).re := ready
  obtain ⟨a, rfl⟩ := cover i initial
  have source : far.Ready ((S.actual.reindex pick).test a).path (Y.point a).re := by
    rw [(points a).2.2]
    exact final
  have after := U.target_of_ready numerical a source
  have side : Y.sign a = sign := (points a).1.trans (congrArg Prod.fst owner)
  have band : Y.band a = j := (points a).2.1.trans (congrArg Prod.snd owner)
  have clear : ClearPoint (U.actual.test a) sign j (Y.point a) := by
    simpa only [side, band] using U.clearPoint a
  have above : ((U.actual.test a).geometry.room sign j).good (Y.point a).re < signedHeight sign (Y.point a) := by
    rw [← side]
    apply U.above
    rw [(points a).2.2, side]
    have place := (S.usable (pick a)).1
    rw [show X.sign (pick a) = sign from congrArg Prod.fst owner,
      show X.band (pick a) = j from congrArg Prod.snd owner] at place
    have pos := ((S.actual.test (pick a)).geometry.room sign j).collar_positive
      (X.point (pick a)).re place.1
    exact (sub_lt_self _ pos).trans high
  have fringe := (clear.narrow O ((started a _ after).1 clear.past) keeps).2 above
  have early : replyLead ≤ familyLead U.actual a (Y.point a) := by
    unfold familyLead
    rw [(points a).2.2]
    linarith [(U.actual.test a).geometry_backstep, starts a]
  obtain ⟨here, paid⟩ := decay a sign j (Y.point a) next fringe after early t child neg
  have value := paid word (words _ length)
  have sameLift : (O.evaluation a).lift = (short.seed (pick a)).lift := by
    have same := U.lifts a
    change (U.seed a).lift = mark (S.actual.test (pick a)).path.freeLog at same
    rw [S.free_log] at same
    exact (funext fun s => funext fun l => O.lifts a s l).trans (same.trans (short.lifts (pick a)).symm)
  have sameInput : (O.family.test a).input (Y.point a) =
      (short.actual.test (pick a)).input (X.point (pick a)) :=
    ((O.same_inputs a).input_eq _).symm.trans ((U.input_point a).trans
      ((inputs a).trans (short.input_point (pick a)).symm))
  have cost : (U.actual.test a).path.joinCost j (Y.point a).re =
      (short.actual.test (pick a)).path.joinCost j (X.point (pick a)).re := by
    unfold FreePath.joinCost FreePath.scale
    rw [U.logarithm_eq, U.rate_eq, (points a).2.2, literal]
    rfl
  rw [evaluation_jet_eq_germJet _ here, raw_nextLift, sameInput, cost] at value
  simpa only [nextLift, dite_eq_left next, sameLift] using value

#print axioms trialChildren_atCommonReserve

end Hilbert16.CleanRoom.Series
