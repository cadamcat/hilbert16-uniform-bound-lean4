import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.NativeWindowCleanupRead
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowCommonReservedSecondTrials
import Hilbert16.CleanRoom.Calculus.WindowDatumCleanupReply
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Cleaned transitions at the actual admitted sheet trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R Q ask : PacketRequest m n k b}
  {D : PacketData K} {supply : RoomComplexPathSupply K D}
  {m₀ : ℕ} {b₀ : Space m₀} {R₀ : PacketRequest m m₀ k b₀}
  {ι : Type} {A : ControlledPacketTests F b₀ R₀ ι}
  {near near' : Set (ComplexSpace n)} {order jets d : ℕ}
  {X : WindowFrameTrials C near' order A} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve} {firstPower power side lead step span : ℝ}

/-- The earlier serving supplies both cuts of the selected cleanup trial.
The cleaned transitions are read on the literal working tests, at the same
points and marks as the first serving.
Source: `04-calculus.tex:42–77,494–537,839–869`. -/
theorem exists_cleaned_steps_at_common_datum_reserve {longRequest : PacketRequest m n k b}
    (S : WindowFrameServing C mark firstPower longRequest X)
    (short : WindowFrameServing C mark firstPower R X) (fit : R.Refines longRequest)
    (literal : ∀ i, short.actual.test i = (S.actual.test i).weaken fit)
    {replyLead padding : ℝ} {depth : RayDepth C}
    (padding0 : 0 ≤ padding) (enough : D.familyReserve Q ≤ padding)
    (service : WindowServesRoomsAt C mark order power near depth jets
      ((D.plan Q).working.familyAdmission padding padding0) side lead)
    (weight : side ≤ longRequest.minimumSideWeight) (joins : ∀ j, 4 * longRequest.maximumJoinEpsilon j ≤ (D.plan Q).working.maximumJoinEpsilon j)
    (jet : jets ≤ longRequest.jetOrder) (taylor : jets ≤ longRequest.taylorOrder)
    (back : longRequest.backstep ≤ ((D.plan Q).working.familyAdmission padding padding0).backstep)
    (explicit : ∀ i, ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - (longRequest.backstep)))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) {inner : ℝ}
    (less : inner < power) (powerAt : ∀ i, (S.actual.test i).geometry.sidePower ≤ inner)
    (box : X.box ⊆ near) (oldRoom : X.box ⊆ (D.plan Q).working.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (leadSpan : replyLead < span) (span0 : 0 < span)
    (earlier : ∀ i, (S.actual.test i).geometry.commonStart + (span + padding + step) + 3 < (X.point i).re)
    (reply : RepliesAfterUsing .bounded D supply mark Q ask (sourceCleanupCut K ask) replyLead)
    (full : FullForwardData D)
    (carried : ∀ {κ : Type} (U : ControlledPacketTests F b
        ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) κ),
      ChartCarries C power U → D.carrier.Carries U)
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ ask.derivatives) :
    ∃ H : RateThreshold m, ∃ M > 0, CommonFar short.actual H ∧
      ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ ask.transitions ∧ t.prefixValues = 0) →
        ∃ next : ι → Bool → Fin m → Tag,
          (∀ i sign j (h : j.val + 1 < m), next i sign j = (short.seed i).lift sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt short.actual X.point (fun i => (X.sign i, X.band i)) (fun i => (short.seed i).lift)
            next (fun sign j => C.logarithm sign j j) K.toPacketAtlas true Z d H M := by
  obtain ⟨gate, common, κ, pick, Y, U, admitted, hasFloor, starts, inputs, points, cover⟩ :=
    S.exists_second_trials_atCommonReserve D (ChildCut.ofDatum D Q) padding0 enough service weight joins jet taylor back explicit shape floor less powerAt
      box oldRoom span0 step0 stepLead earlier carried
  let seed (a : κ) : PacketFlagEvaluation K (U.actual.test a) :=
    Seed.onFrame background logarithm (U.seed a) ((U.seed a).lift true C.firstBand)
  obtain ⟨O, keeps, cleaned⟩ := U.exists_cleaned_reply_of_admission reply full hasFloor admitted seed (fun _ => rfl)
  have early (a : κ) : (U.actual.test a).workingAnchor - (ChildCut.ofDatum D Q).working.backstep + replyLead < (Y.point a).re := by
    rw [← (U.actual.test a).geometry_backstep, starts, (points a).2.2]
    linarith
  refine exists_cleaned_steps_on_sheet_trials short U seed O keeps cleaned words (fun _ => rfl)
    (fun sign j => congrFun (congrFun (congrFun logarithm sign) j) j) early common ?_
  intro i ready
  have ready' : gate.Ready (S.actual.test i).path (X.point i).re := by
    rw [literal i] at ready
    exact ready
  obtain ⟨a, rfl⟩ := cover i ready'
  refine ⟨a, inputs a, Prod.ext (points a).1 (points a).2.1, ?_, ?_, ?_⟩
  · have same := U.lifts a
    change (U.seed a).lift = mark (S.actual.test (pick a)).path.freeLog at same
    rw [S.free_log] at same
    exact same.trans (short.lifts (pick a)).symm
  · intro e _
    rw [(points a).2.2, literal (pick a)]
    rfl
  · rw [(points a).1, (points a).2.1, (points a).2.2]
    intro high
    rw [literal] at high
    change ((S.actual.test (pick a)).geometry.room (X.sign (pick a)) (X.band (pick a))).good (X.point (pick a)).re <
      signedHeight (X.sign (pick a)) (X.point (pick a)) at high
    have place := (S.usable (pick a)).1
    have positive := ((S.actual.test (pick a)).geometry.room (X.sign (pick a)) (X.band (pick a))).collar_positive
      (X.point (pick a)).re place.1
    exact (sub_lt_self _ positive).trans high

#print axioms exists_cleaned_steps_at_common_datum_reserve

end Hilbert16.CleanRoom.Series
