import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowCalculationEdge
import Hilbert16.CleanRoom.Calculus.ReservedWindowContinuation
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedSuccessor
import Hilbert16.CleanRoom.Calculus.RoomService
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
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.RequestRooms.AngularRooms
/-! # The next calculation edge of a prepared answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {R Q : PacketRequest m n k b}

set_option maxHeartbeats 4500000 in
/-- Serve the selected child at its admission, with a common advance
paying the earlier cut, then use its exact literal reply as the next edge.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1354`;
`04-calculus.tex:42–77,95–158,223–241`. -/
theorem calculationStep_at_admitted_answer
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (old : SelectedHistoryFamily (P.windowHistoryStates first paid joins service regime within below).availability 2 R)
    (held : WindowTrackedFamily V near growth old.family old.evaluation)
    (a' : P.Answer) (later : LaterRequestExtension R (P.working a'))
    (shorter : R.backstep < (P.working a').backstep) (word : [] ∈ (P.working a').derivatives)
    (range : ∀ i sign j z, z ∈ ((old.family.test i).geometry.room sign j).domain →
      (old.family.test i).ordinary.value z ∈ (P.working a').ordinary.larger)
    (payment : PaysFiniteRequest Q (P.working a')) (advance : ℝ) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ Z : SelectedHistoryFamily H.availability 2 (P.working a'),
      CalculationStep old Z ∧ WindowTrackedFamily V near growth Z.family Z.evaluation ∧
        advance ≤ (Z.family.test 0).workingAnchor - (old.family.test 0).workingAnchor ∧
        Z.GrowthAt Q growth ∧ SelectedRateEstimates Z growth ∧ SelectedReplyEstimates Z ∧
        (ClockValuesAtMost old.family.threshold 0 → ClockValuesAtMost Z.family.threshold 0) ∧
        (∀ i sign j, ((Z.family.test i).geometry.room sign j).domain ⊆
          ((old.family.test i).geometry.room sign j).domain) ∧
        ∀ i, (Z.history i).answer = a' := by
  let W := P.admission a'
  have readingBack : (P.working a').backstep ≤ W.backstep :=
    le_add_of_nonneg_right (P.reserve_nonnegative a')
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
  obtain ⟨bound, jet, taylor, capped⟩ := below a'
  obtain ⟨_, _, lead, lead0, starts⟩ := windowInnerRequest_servesStarts (window bound) W jet taylor capped ordinary
    R.retainedJoins roomSide eps positive (fun j here => (angles 0 j) ▸ kept 0 j here)
  obtain ⟨p', delay, B, seed, low', upper, L, _⟩ :=
    tracked.later_with_phase (W := W) service regime old.forward positive angular
      (fun i => (old.evaluation i).flag) held.lifts low high (fun i => (power i).ge)
      (shorter.trans_le readingBack) kept ordinary contains lead0 starts backgrounds
      (horizontalPhase_belowSide_of_reserved P a' word) (ControlFit.of_refines W.refines_refl)
      Subset.rfl (enter := 0) (fun i sign j z here _ => by
        have h := range i sign j z here
        rw [tracked.ordinary i, O.test_value] at h
        exact h) 0
  let shift := max delay (max (W.backstep - R.backstep) (max advance 0))
  have paidBack : W.backstep - R.backstep ≤ shift := (le_max_left _ _).trans (le_max_right _ _)
  have nonneg : 0 ≤ shift := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨Z, exactZ, floor, successor, expressions, clock, phase, estimates, clocks, _, next, _, inRooms,
    rates, stored⟩ :=
    selected_window_successor_at_admission P first paid joins service regime within below a'
      old held L low' (upper.le.trans high) (le_max_left _ _) paidBack
  have anchor : advance ≤ (Z.family.test 0).workingAnchor - (old.family.test 0).workingAnchor := by
    rw [(successor 0).2.1, add_sub_cancel_left]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have backstep : (P.working a').backstep ≤ R.backstep + shift := by linarith only [paidBack, readingBack]
  refine ⟨Z, ⟨later, exactZ, floor, expressions, clock, phase, ⟨shift, nonneg, backstep, successor⟩⟩,
    next, anchor, fun L ext => ?_, rates, estimates, clocks, inRooms, stored⟩
  have grows := next.labels L (ext.refines.trans payment.refines)
  refine ⟨grows, fun q => ?_⟩
  obtain ⟨_, state⟩ := exactZ q
  rw [state]
  exact framePolyLabelGrowth_reindex _ _ _ _ _ grows

#print axioms calculationStep_at_admitted_answer

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
