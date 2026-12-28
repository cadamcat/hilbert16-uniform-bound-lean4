import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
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
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.RequestRooms.AngularRooms
/-! # The later family of a prepared bounded history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4800000 in
/-- For a later fitted request choose its prepared answer before the
common shift. Every shift beyond the admitted cut produces the actual
literal continuation, on the same paths and within the old rooms.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:42–77,95–158,223–241`. -/
private theorem PreparedScalarAnswers.windowHistories_rebase_of_reference
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∀ (certificate : ∀ R : PacketRequest m n k b, SelectedHistoryFamily H.availability 2 R → Prop),
      (∀ R S, certificate R S →
        ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation) →
      (∀ (a : P.Answer) (S : SelectedHistoryFamily H.availability 2 (P.working a)),
        WindowTrackedFamily V near growth S.family S.evaluation →
        ∀ B : ControlledPacketTests F b (P.admission a) ℕ,
          S.family = P.reading a B → B.InAngularRooms → V.carrier.Carries B → certificate (P.working a) S) →
      RebaseWithRoomInclusions H.availability 2 growth certificate True := by
  dsimp only
  intro certificate trackedInput certify _ old certified
  obtain ⟨a, rfl, held⟩ := trackedInput _ old certified
  intro R' later _ range fit _
  let R := P.working a
  let Q := withPhase R' (R.backstep + 1)
  obtain ⟨a', payment, extension, joins', fits⟩ := P.later a Q (withPhase_later _ later)
  obtain ⟨large, fitted⟩ := fits (withPhase_fits _ fit)
  let W := P.admission a'
  have refines : R'.Refines (P.working a') := (withPhase_refines R' _).trans payment.refines
  have word : [] ∈ (P.working a').derivatives := payment.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < (P.working a').backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans payment.refines.2.2.2.2.2.2.2.2.2.2.1)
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
    ((old.family.test i).join_epsilon_guard j).trans (extension.2.1 j here)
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
        exact large h) 0
  let minimum := max delay (max 0 (W.backstep - R.backstep))
  have min0 : 0 ≤ minimum := (le_max_left _ _).trans (le_max_right _ _)
  have before : W.backstep - R.backstep ≤ minimum := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P.working a', refines, extension, fitted, joins', payment.collar, minimum, min0, ?_, fun shift far => ?_⟩
  · linarith only [before, readingBack]
  obtain ⟨Z, exactZ, floor, successor, expressions, clock, phase, _, _, _, next, _, inRooms, _, _,
      earlier, literal, angularEarlier, carriedEarlier⟩ :=
    selected_window_successor_withReference P first paid joins service regime within below a'
      old held L low' (upper.le.trans high) ((le_max_left _ _).trans far) (before.trans far)
  refine ⟨Z, exactZ, floor, successor, expressions, clock, phase,
    certify a' Z next earlier literal angularEarlier carriedEarlier,
    fun demand ext => ?_, fun _ q sign j z here => inRooms q sign j here⟩
  have grows := next.labels demand (ext.refines.trans refines)
  refine ⟨grows, fun q => ?_⟩
  obtain ⟨_, state⟩ := exactZ q
  rw [state]
  exact framePolyLabelGrowth_reindex _ _ _ _ _ grows

set_option maxHeartbeats 4800000 in
/-- For a later fitted request choose its prepared answer before the
common shift. Every shift beyond the admitted cut produces the actual
literal continuation, on the same paths and within the old rooms.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:42–77,95–158,223–241`. -/
theorem PreparedScalarAnswers.windowHistories_rebase
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let H := P.windowHistoryStates first paid joins service regime within below
    RebaseWithRoomInclusions H.availability 2 growth
      (fun R S => ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation) True :=
  P.windowHistories_rebase_of_reference first paid joins service regime within below window backgrounds
    (fun R S => ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation)
    (fun _ _ h => h) (fun a _ held _ _ _ _ => ⟨a, rfl, held⟩)

set_option maxHeartbeats 4800000 in
/-- The selected rebase retains its actual admitted reference, with
its angular rooms and carried tests. The working tests are its literal
restriction throughout the rebase.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:42–77,95–158,223–241`. -/
theorem PreparedScalarAnswers.windowHistories_rebase_withReference
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let H := P.windowHistoryStates first paid joins service regime within below
    RebaseWithRoomInclusions H.availability 2 growth
      (fun R S => ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation ∧
        ∃ B : ControlledPacketTests F b (P.admission a) ℕ,
          HEq S.family (P.reading a B) ∧ B.InAngularRooms ∧ V.carrier.Carries B) True := by
  apply P.windowHistories_rebase_of_reference first paid joins service regime within below window backgrounds
  · rintro _ _ ⟨a, read, tracked, _⟩
    exact ⟨a, read, tracked⟩
  · intro a _ tracked B literal angular carried
    exact ⟨a, rfl, tracked, B, heq_of_eq literal, angular, carried⟩

#print axioms PreparedScalarAnswers.windowHistories_rebase
#print axioms PreparedScalarAnswers.windowHistories_rebase_withReference

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
