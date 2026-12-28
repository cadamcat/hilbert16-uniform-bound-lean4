import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.ReservedWindowAdmissionReply
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWindowRealPaths
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared reply of a real-column family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι κ : Type}

/-- Put the earlier real trials on their entire free paths, keeping
their exact test data and marks. This gives the admission before reading
any packet value at its selected working cut.
Source: `04-calculus.tex:42–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.exists_windowAdmission
    {R W : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ι} {O : StripTests n b ι} {far : RateThreshold m} {gap : ℝ}
    {point : κ → RealPoint V.chart A O far gap}
    (Y : PointRays V.chart V.mark V.power W A O far point)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAbout (fun i => (A.test i).path.anchor) O.start) :
    let Q (i : κ) := FreePath.entireContinuation (Y.actual.test i).path (Y.actual.free_rules i)
    ∃ (B : ControlledPacketTests F b W κ) (flags : ∀ i, PacketFlagEvaluation C (B.test i)),
      WindowTrackedPath V near B (O.reindex fun i => (point i).member) box ∧ B.InAngularRooms ∧
        Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
        ∀ i, ∃ (agrees : AgreesAfter (Y.actual.test i).path (Q i) (Y.actual.test i).geometry.commonStart)
          (start : (Q i).start ≤ (Y.actual.test i).geometry.commonStart) (whole : (Q i).domain = univ),
          B.test i = (Y.actual.test i).onRay agrees start whole ∧ (flags i).lift = (Y.seed i).lift := by
  let Q (i : κ) := FreePath.entireContinuation (Y.actual.test i).path (Y.actual.free_rules i)
  have agrees (i : κ) : AgreesAfter (Y.actual.test i).path (Q i) (Y.actual.test i).geometry.commonStart :=
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have start (i : κ) : (Q i).start ≤ (Y.actual.test i).geometry.commonStart := (Y.actual.test i).geometry.path_start
  have whole (i : κ) : (Q i).domain = univ := rfl
  have pathRules (i : κ) : ExplicitPath (Q i) (Y.actual.test i).geometry.commonStart := by
    have old := explicit (point i).member
    have kept : ExplicitPath (Q i) ((A.test (point i).member).workingAnchor - R.backstep) :=
      old.of_same (Y.free_log i) (Y.anchor i) ((Y.marks i).trans old.free_marks) (Y.path_start i)
        (A.test (point i).member).path_backstep
    exact kept.mono ((point i).cut.trans (Y.started i))
  obtain ⟨B, flags, T, angular, taylor, common, tests⟩ :=
    Y.exists_windowTrackedPath compact inside range slow Q agrees start whole pathRules
  exact ⟨B, flags, T, angular, taylor, common, fun i => ⟨agrees i, start i, whole i, (tests i).1, (tests i).2⟩⟩

/-- Continue the admitted real-column trials on their entire free paths
and read the selected answer at its literal cut. The physical reading
starts the selected reserve to the right of the admitted trial's start.
Source: `04-calculus.tex:42–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.exists_reservedWindowReply {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ι} {O : StripTests n b ι} {far : RateThreshold m} {gap : ℝ}
    {point : κ → RealPoint V.chart A O far gap}
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (Y : PointRays V.chart V.mark V.power (P.admission a) A O far point)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAbout (fun i => (A.test i).path.anchor) O.start) :
    ∃ (B : ControlledPacketTests F b (P.admission a) κ)
      (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
      (answer : FlagPacketResponse (P.reading a B) seed),
      WindowTrackedPath V near B (O.reindex fun i => (point i).member) box ∧
      B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder) ∧
      V.carrier.Carries B ∧ answer.family = P.reading a B ∧
      WindowTrackedFamily V near growth answer.family answer.evaluation ∧
      CommonFar B B.threshold ∧
      ∀ i, (B.test i).geometry.commonStart = (Y.actual.test i).geometry.commonStart ∧
        (answer.family.test i).geometry.commonStart = (Y.actual.test i).geometry.commonStart + P.reserve a ∧
        (answer.family.test i).path.freeLog = (A.test (point i).member).path.freeLog ∧
        (answer.family.test i).path.anchor = (A.test (point i).member).path.anchor ∧
        (answer.family.test i).path.uncappedAnchor = freeMarks (A.test (point i).member).path ∧
        (∀ l, (answer.family.test i).path.referenceLog (F.freeNode l) =
          (A.test (point i).member).path.referenceLog (F.freeNode l)) ∧
        (answer.family.test i).path.referenceBackground = (Y.actual.test i).path.referenceBackground ∧
        (answer.family.test i).path.referenceLog = (Y.actual.test i).path.referenceLog ∧
        (answer.family.test i).path.rate = (Y.actual.test i).path.rate ∧
        (answer.family.test i).geometry.epsilon = (P.working a).maximumJoinEpsilon ∧
        (answer.family.test i).geometry.sidePower = V.power := by
  obtain ⟨B, flags, T, angular, taylor, common, tests⟩ := Y.exists_windowAdmission explicit compact inside range slow
  have powers (i : κ) : (B.test i).geometry.sidePower = V.power := by
    obtain ⟨_, _, _, test, _⟩ := tests i
    rw [test]
    exact Y.side_power i
  have carried : V.carrier.Carries B := V.carrier_carries.mpr
    ⟨T.rulesTo, fun i => (powers i).le, T.references, taylor⟩
  let seed (i : κ) := weakenFlag (flags i) (refines_replyReference (P.working a) (P.reserve_nonnegative a))
  have marks (i : κ) : (seed i).lift = V.mark (B.test i).path.freeLog := by
    change (flags i).lift = _
    obtain ⟨_, _, _, test, lift⟩ := tests i
    rw [lift, Y.lifts, test]
    exact congrArg V.mark (Y.free_log i).symm
  obtain ⟨answer, family, tracked, _, _⟩ :=
    WindowTrackedPath.reply_atAdmission P a T angular taylor V.room le_rfl powers seed marks
  refine ⟨B, seed, answer, T, angular, taylor, carried, family, tracked, common, fun i => ?_⟩
  have cut : ((P.reading a B).test i).geometry.commonStart =
      (B.test i).geometry.commonStart + P.reserve a := by
    rw [((P.reading a B).test i).geometry_backstep, (B.test i).geometry_backstep]
    change (B.test i).workingAnchor - (P.working a).backstep =
      (B.test i).workingAnchor - ((P.working a).backstep + P.reserve a) + P.reserve a
    ring
  obtain ⟨_, _, _, test, _⟩ := tests i
  rw [family]
  refine ⟨?_, ?_, ?_⟩
  · rw [test]
    rfl
  · rw [cut, test]
    rfl
  · change (B.test i).path.freeLog = (A.test (point i).member).path.freeLog ∧
        (B.test i).path.anchor = (A.test (point i).member).path.anchor ∧
        (B.test i).path.uncappedAnchor = freeMarks (A.test (point i).member).path ∧
        (∀ l, (B.test i).path.referenceLog (F.freeNode l) =
          (A.test (point i).member).path.referenceLog (F.freeNode l)) ∧
        (B.test i).path.referenceBackground = (Y.actual.test i).path.referenceBackground ∧
        (B.test i).path.referenceLog = (Y.actual.test i).path.referenceLog ∧
        (B.test i).path.rate = (Y.actual.test i).path.rate ∧
        (B.test i).geometry.epsilon = (P.admission a).maximumJoinEpsilon ∧
        (B.test i).geometry.sidePower = V.power
    rw [test]
    exact ⟨Y.free_log i, Y.anchor i, Y.marks i, Y.free_reference i, rfl, rfl, rfl, Y.joins i, Y.side_power i⟩

#print axioms PointRays.exists_windowAdmission
#print axioms PointRays.exists_reservedWindowReply

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
