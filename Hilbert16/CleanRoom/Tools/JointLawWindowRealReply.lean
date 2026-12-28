import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedPoints
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowPathReply
import Hilbert16.CleanRoom.Tools.JointLawWindowRealPaths
import Hilbert16.RequestRooms.AngularRooms
/-! # The selected scalar reply of the common real-column family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι κ : Type}

/-- The selected native reply preserves the tests on the worked rooms
when the real-column family is continued to its entire free rays.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,95–127,223–241`. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.exists_windowRealReply_withGeometry {R₁ : PacketRequest m n k b}
    {A : ControlledPacketTests F b R₁ ι} {O : StripTests n b ι} {far : RateThreshold m} {gap : ℝ}
    {point : κ → RealPoint V.chart A O far gap}
    (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (Y : PointRays V.chart V.mark V.power (P.working a) A O far point)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAbout (fun i => (A.test i).path.anchor) O.start) :
    ∃ (B : ControlledPacketTests F b (P.working a) κ) (E : ∀ u, PacketEvaluation C (B.test u)),
      Nonempty (DifferentiatedPacketBounds B E) ∧ WindowTrackedFamily V near growth B E ∧ BoundedTestStrips B.test ∧
      CommonFar B B.threshold ∧
      ∀ u, (B.test u).geometry.commonStart = (Y.actual.test u).geometry.commonStart ∧
        (B.test u).geometry.error = (Y.actual.test u).geometry.error ∧
        (B.test u).geometry.sideWeight = (Y.actual.test u).geometry.sideWeight ∧
        (∀ sign j, ((B.test u).geometry.room sign j).domain = ((Y.actual.test u).geometry.room sign j).domain) ∧
        (B.test u).ordinary = O.test (P.working a).jetOrder (point u).member ∧
        (B.test u).path.freeLog = (A.test (point u).member).path.freeLog ∧
        (B.test u).path.anchor = (A.test (point u).member).path.anchor ∧
        (B.test u).path.uncappedAnchor = freeMarks (A.test (point u).member).path ∧
        (∀ l, (B.test u).path.referenceLog (F.freeNode l) = (A.test (point u).member).path.referenceLog (F.freeNode l)) ∧
        (B.test u).path.referenceBackground = (Y.actual.test u).path.referenceBackground ∧
        (B.test u).path.referenceLog = (Y.actual.test u).path.referenceLog ∧
        (B.test u).path.rate = (Y.actual.test u).path.rate ∧
        (B.test u).geometry.epsilon = (P.working a).maximumJoinEpsilon ∧
        (B.test u).geometry.sidePower = V.power := by
  let Q (u : κ) := FreePath.entireContinuation (Y.actual.test u).path (Y.actual.free_rules u)
  have agrees (u : κ) : AgreesAfter (Y.actual.test u).path (Q u) (Y.actual.test u).geometry.commonStart :=
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have start (u : κ) : (Q u).start ≤ (Y.actual.test u).geometry.commonStart := (Y.actual.test u).geometry.path_start
  have whole (u : κ) : (Q u).domain = univ := rfl
  have rules (u : κ) : ExplicitPath (Q u) (Y.actual.test u).geometry.commonStart := by
    have original := explicit (point u).member
    have kept : ExplicitPath (Q u) ((A.test (point u).member).workingAnchor - R₁.backstep) :=
      original.of_same (Y.free_log u) (Y.anchor u) ((Y.marks u).trans original.free_marks) (Y.path_start u)
        (A.test (point u).member).path_backstep
    exact kept.mono ((point u).cut.trans (Y.started u))
  obtain ⟨B, seed, T, angular, taylor, common, tests⟩ := Y.exists_windowTrackedPath compact inside range slow Q agrees start whole rules
  have powers (u : κ) : (B.test u).geometry.sidePower = V.power := by
    rw [(tests u).1]
    exact Y.side_power u
  have lifts (u : κ) : (seed u).lift = V.mark (B.test u).path.freeLog := by
    rw [(tests u).2, Y.lifts, (tests u).1]
    exact congrArg V.mark (Y.free_log u).symm
  obtain ⟨answer, family, tracked, _⟩ := T.reply P a angular taylor V.room le_rfl powers seed lifts
  have strips : BoundedTestStrips B.test := by
    refine ⟨O.width, O.bound, O.width_positive, O.bound_positive.le, fun u z _ thin => ?_⟩
    rw [(tests u).1]
    change z ∈ (Y.actual.test u).ordinary.domain ∧ ‖deriv (Y.actual.test u).ordinary.value z‖ ≤ O.bound
    rw [Y.ordinary, O.test_domain, O.test_value]
    exact ⟨thin, O.slope_bound (point u).member z thin⟩
  refine ⟨answer.family, answer.evaluation, ⟨answer.bounds⟩, tracked, family.symm ▸ strips, family.symm ▸ common, fun u => ?_⟩
  rw [show answer.family.test u = B.test u from congrArg (fun A => A.test u) family, (tests u).1]
  exact ⟨rfl, rfl, rfl, fun _ _ => rfl, Y.ordinary u, Y.free_log u, Y.anchor u, Y.marks u, Y.free_reference u,
    rfl, rfl, rfl, Y.joins u, Y.side_power u⟩

/-- The selected real-column reply with its original test comparisons. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.exists_windowRealReply {R₁ : PacketRequest m n k b}
    {A : ControlledPacketTests F b R₁ ι} {O : StripTests n b ι} {far : RateThreshold m} {gap : ℝ}
    {point : κ → RealPoint V.chart A O far gap}
    (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (Y : PointRays V.chart V.mark V.power (P.working a) A O far point)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAbout (fun i => (A.test i).path.anchor) O.start) :
    ∃ (B : ControlledPacketTests F b (P.working a) κ) (E : ∀ u, PacketEvaluation C (B.test u)),
      Nonempty (DifferentiatedPacketBounds B E) ∧ WindowTrackedFamily V near growth B E ∧ BoundedTestStrips B.test ∧
      CommonFar B B.threshold ∧
      ∀ u, (B.test u).geometry.commonStart = (Y.actual.test u).geometry.commonStart ∧
        (B.test u).geometry.error = (Y.actual.test u).geometry.error ∧
        (B.test u).geometry.sideWeight = (Y.actual.test u).geometry.sideWeight ∧
        (∀ sign j, ((B.test u).geometry.room sign j).domain = ((Y.actual.test u).geometry.room sign j).domain) ∧
        (B.test u).ordinary = O.test (P.working a).jetOrder (point u).member ∧
        (B.test u).path.freeLog = (A.test (point u).member).path.freeLog ∧
        (B.test u).path.anchor = (A.test (point u).member).path.anchor ∧
        (B.test u).path.uncappedAnchor = freeMarks (A.test (point u).member).path ∧
        (∀ l, (B.test u).path.referenceLog (F.freeNode l) = (A.test (point u).member).path.referenceLog (F.freeNode l)) ∧
        (B.test u).path.referenceBackground = (Y.actual.test u).path.referenceBackground ∧
        (B.test u).path.referenceLog = (Y.actual.test u).path.referenceLog ∧
        (B.test u).path.rate = (Y.actual.test u).path.rate := by
  obtain ⟨B, E, bounds, tracked, strip, common, read⟩ :=
    Y.exists_windowRealReply_withGeometry P a explicit compact inside range slow
  refine ⟨B, E, bounds, tracked, strip, common, fun u => ?_⟩
  obtain ⟨start, error, weight, rooms, ordinary, free, anchor, marks, reference, background, logs, rate, _⟩ := read u
  exact ⟨start, error, weight, rooms, ordinary, free, anchor, marks, reference, background, logs, rate⟩

#print axioms PointRays.exists_windowRealReply_withGeometry
#print axioms PointRays.exists_windowRealReply

end Hilbert16.CleanRoom.JointGrowth
