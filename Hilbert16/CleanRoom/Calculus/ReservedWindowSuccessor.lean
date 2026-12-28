import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.PreparedWindowSuccessorReply
import Hilbert16.CleanRoom.Calculus.ReservedWindowContinuation
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowTrackedLater
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.RequestRooms.AngularRooms
/-! # A successor at the selected answer of a bounded window calculation

The actual later answer determines the request. The reserved ordinary room
serves the tracked strip, with the old joins carried to the later cut.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:46–77,95–158,223–241`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {S : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn S}

set_option maxHeartbeats 4500000 in
/-- Serve the chosen later answer on the same bounded strip and on literal
later cuts, for all sufficiently large common shifts. The actual
selected reply supplies the rate and gap bounds of the new family. -/
theorem windowSuccessor_atReservedAnswer_withRates {bound : ℕ} {cap : Fin m → ℝ}
    (service : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) {R : PacketRequest m n k b}
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (a' : P.answers.Answer) (later : LaterRequestExtension R (P.answers.working a'))
    (shorter : R.backstep < (P.answers.working a').backstep)
    (word : [] ∈ (P.answers.working a').derivatives)
    (jet : (P.answers.working a').jetOrder ≤ bound) (taylor : (P.answers.working a').taylorOrder ≤ bound)
    (capped : ∀ j, (P.answers.working a').maximumJoinEpsilon j ≤ cap j)
    (range : ∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
      (old.family.test i).ordinary.value z ∈ (P.answers.working a').ordinary.larger) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (P.answers.working a').backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
        (P.windowTrackedHistories S regime within).rate (P.answers.working a'),
        Z.Exact ∧ Z.StartFloor ∧ old.Successor shift Z ∧ ExpressionsKept old.family Z.family ∧
        (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase Z.family ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
        Z.GrowthAt (P.answers.working a') growth ∧
        (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test i).geometry.room sign j).domain) ∧
        SelectedRateEstimates Z growth ∧ SelectedReplyEstimates Z ∧
        (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
        ∀ i, (Z.history i).answer = a' := by
  let W := P.answers.working a'
  obtain ⟨O, box, tracked⟩ := held.trackedWindow
  obtain ⟨p, low, high, power⟩ := held.power
  obtain ⟨⟨roomSide, eps⟩, _, angular⟩ := held.angular
  have angles (i : ℕ) (j : Fin m) : (old.family.test i).geometry.epsilon j = eps j := (angular i).1 j
  have positive (j : Fin m) : 0 < eps j := by
    rw [← angles 0 j]
    exact (old.family.test 0).geometry.epsilon_positive j
  have kept (i : ℕ) (j : Fin m) (here : j ∈ R.retainedJoins) :
      (old.family.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j :=
    ((old.family.test i).join_epsilon_guard j).trans (later.2.1 j here)
  obtain ⟨ordinary, contains⟩ := exists_ordinaryRoom_containing b tracked.compact
  obtain ⟨_, _, lead, lead0, starts⟩ := windowInnerRequest_servesStarts service W jet taylor capped ordinary
    R.retainedJoins roomSide eps positive (fun j here => (angles 0 j) ▸ kept 0 j here)
  obtain ⟨p', delay, B, seed, low', below, L, -⟩ :=
    tracked.later (W := W) S regime old.forward positive angular
      (fun i => (old.evaluation i).flag) held.lifts low high (fun i => (power i).ge) shorter
      kept ordinary contains lead0 starts backgrounds P.answers a' word (ControlFit.of_refines W.refines_refl)
      Subset.rfl (enter := 0) (fun i sign j z here _ => by
        have h := range i sign j z here
        rw [tracked.ordinary i, O.test_value] at h
        exact h) 0
  let minShift := max delay (max 0 (W.backstep - R.backstep))
  have nonneg : 0 ≤ minShift := (le_max_left _ _).trans (le_max_right _ _)
  have covers : W.backstep - R.backstep ≤ minShift := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨minShift, nonneg, by linarith, fun shift ready => ?_⟩
  have advance : delay ≤ shift := (le_max_left _ _).trans ready
  obtain ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, estimates, clocks, _, next, _, inRooms, rates, stored⟩ :=
    selected_window_successor_on_later_tests_withAnswer (within := within) a' old held L low' (below.le.trans high)
      advance (covers.trans ready)
  refine ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, ?_, inRooms, rates, estimates, clocks, stored⟩
  intro demand ext
  have grows := next.labels demand ext.refines
  refine ⟨grows, fun i => ?_⟩
  obtain ⟨_, state⟩ := exactZ i
  rw [state]
  exact framePolyLabelGrowth_reindex _ _ _ _ _ grows

set_option maxHeartbeats 4500000 in
/-- Serve the chosen later answer on the same bounded strip and on literal
later cuts, for all sufficiently large common shifts. -/
theorem windowSuccessor_atReservedAnswer {bound : ℕ} {cap : Fin m → ℝ}
    (service : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) {R : PacketRequest m n k b}
    (old : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
      (P.windowTrackedHistories S regime within).rate R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (a' : P.answers.Answer) (later : LaterRequestExtension R (P.answers.working a'))
    (shorter : R.backstep < (P.answers.working a').backstep)
    (word : [] ∈ (P.answers.working a').derivatives)
    (jet : (P.answers.working a').jetOrder ≤ bound) (taylor : (P.answers.working a').taylorOrder ≤ bound)
    (capped : ∀ j, (P.answers.working a').maximumJoinEpsilon j ≤ cap j)
    (range : ∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
      (old.family.test i).ordinary.value z ∈ (P.answers.working a').ordinary.larger) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ (P.answers.working a').backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ Z : SelectedHistoryFamily (P.windowTrackedHistories S regime within).supply
        (P.windowTrackedHistories S regime within).rate (P.answers.working a'),
        Z.Exact ∧ Z.StartFloor ∧ old.Successor shift Z ∧ ExpressionsKept old.family Z.family ∧
        (∃ t ∈ Z.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase Z.family ∧ (P.windowTrackedHistories S regime within).certified _ Z ∧
        Z.GrowthAt (P.answers.working a') growth ∧
        (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test i).geometry.room sign j).domain) ∧
        ∀ i, (Z.history i).answer = a' := by
  obtain ⟨minimum, nonnegative, covers, serve⟩ :=
    windowSuccessor_atReservedAnswer_withRates service backgrounds old held a'
      later shorter word jet taylor capped range
  refine ⟨minimum, nonnegative, covers, fun shift allowed => ?_⟩
  obtain ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, grows, rooms, _, _, _, stored⟩ :=
    serve shift allowed
  exact ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, grows, rooms, stored⟩

#print axioms windowSuccessor_atReservedAnswer_withRates
#print axioms windowSuccessor_atReservedAnswer

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
