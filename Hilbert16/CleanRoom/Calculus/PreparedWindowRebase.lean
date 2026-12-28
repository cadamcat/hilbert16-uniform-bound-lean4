import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.PreparedWindowSuccessorReply
import Hilbert16.CleanRoom.Calculus.RequestCeiling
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
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.RequestRooms.AngularRooms
/-! # Rebase a selected bounded scalar history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn S}

set_option maxHeartbeats 4500000 in
/-- The window histories rebase at every later served request, on
literal later cuts of the original path and the same ordinary strip.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:46–77,95–158,223–241`. -/
theorem windowHistories_later
    (window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    (P.windowTrackedHistories S regime within).LaterFamilies := by
  rintro _ old ⟨a, rfl, held⟩ R' later _ range fit _
  let R := P.answers.working a
  let Q := withPhase R' (R.backstep + 1)
  obtain ⟨a', paid, extension, joins, fits⟩ := P.answers.later a Q (withPhase_later _ later)
  obtain ⟨large, fitted⟩ := fits (withPhase_fits _ fit)
  let W := P.answers.working a'
  obtain ⟨bound, jetW, taylorW, belowW⟩ := within.2 a'
  have refines : R'.Refines W := (withPhase_refines R' _).trans paid.refines
  have word : [] ∈ W.derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨O, box, tracked⟩ := held.trackedWindow
  obtain ⟨p, low, high, power⟩ := held.power
  obtain ⟨⟨roomSide, eps⟩, _, angular⟩ := held.angular
  have angles (i : ℕ) (j : Fin m) : (old.family.test i).geometry.epsilon j = eps j := (angular i).1 j
  have eps0 (j : Fin m) : 0 < eps j := by
    rw [← angles 0 j]
    exact (old.family.test 0).geometry.epsilon_positive j
  obtain ⟨O₁, contains⟩ := exists_ordinaryRoom_containing b tracked.compact
  let base : PacketRequest m n k b := { W with jetOrder := max W.jetOrder W.taylorOrder, ordinary := O₁ }
  obtain ⟨_, _, lead, lead0, select⟩ := window bound base (max_le jetW taylorW) taylorW belowW
  let inner := windowInnerRequest W O₁ R.retainedJoins roomSide eps eps0
  have agrees : base.SameBeforeCeiling inner := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have angle i j (here : j ∈ R.retainedJoins) : (old.family.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j :=
    ((old.family.test i).join_epsilon_guard j).trans (extension.2.1 j here)
  have smaller (j : Fin m) : inner.maximumJoinEpsilon j ≤ base.maximumJoinEpsilon j := by
    change (if j ∈ R.retainedJoins then eps j else min (W.maximumJoinEpsilon j) (eps j / 2)) ≤ W.maximumJoinEpsilon j
    split
    · next hj =>
      rw [← angles 0 j]
      exact angle 0 j hj
    · exact min_le_left _ _
  obtain ⟨s, rooms⟩ := select inner agrees smaller
  obtain ⟨p', delay, B, seed, low', below, L, -⟩ := tracked.later (W := W) S regime old.forward eps0 angular
    (fun i => (old.evaluation i).flag) held.lifts low high (fun i => (power i).ge) (joins := R.retainedJoins) shorter
    angle O₁ contains lead0 rooms.startsAt backgrounds P.answers a' word (ControlFit.of_refines W.refines_refl)
    Subset.rfl (enter := 0) (fun i sign j z here _ => by
      have h := range i sign j z here
      rw [tracked.ordinary i, O.test_value] at h
      exact large h) 0
  refine ⟨W, refines, extension, fitted, joins, paid.collar, max delay (max 0 (W.backstep - R.backstep)),
    (le_max_left _ _).trans (le_max_right _ _), ?_, fun shift far => ?_⟩
  · linarith [le_max_right delay (max 0 (W.backstep - R.backstep)), le_max_right 0 (W.backstep - R.backstep)]
  have advance : delay ≤ shift := (le_max_left _ _).trans far
  have back : W.backstep - R.backstep ≤ shift := ((le_max_right _ _).trans (le_max_right _ _)).trans far
  obtain ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, _, _, _, next, _, inRooms, _⟩ :=
    selected_window_successor_on_later_tests (within := within) a' old held L low' (below.le.trans high) advance back
  refine ⟨Z, exactZ, floor, successor, expressions, clock, phase, certified, ?_, fun _ q sign j z here => inRooms q sign j here⟩
  intro demand ext
  have grows := next.labels demand (ext.refines.trans refines)
  refine ⟨grows, fun q => ?_⟩
  obtain ⟨_, state⟩ := exactZ q
  rw [state]
  exact framePolyLabelGrowth_reindex _ _ _ _ _ grows

#print axioms windowHistories_later

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
