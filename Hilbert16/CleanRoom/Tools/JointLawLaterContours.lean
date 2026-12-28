import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawEarlierSideComparisonThreshold
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSameContours
import Hilbert16.CleanRoom.Tools.JointLawUniformNativeRoomDrift
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # The good contours of later tests on one path

A later family on the paths of an earlier one, with a larger side weight, a smaller side power and angles which are at
most the earlier ones, has the earlier good contour at each join which keeps its angle, after one common delay. The
sides move inward along the chain of bands, so each entering boundary lies below the earlier contour.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:91–112,142–147,191–205,1080–1115`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- When each side moves inward as soon as its band starts below the earlier side, the later good contours lie below the
earlier sides, and a join which keeps its angle keeps its good contour.
Source: `02-flags.tex:581–634`; `03-separation.tex:106–112,191–205,1107–1115`. -/
theorem SamePhasesAt.good_of_sides {P P' : FreePath F} {old : AngularGeometry P} {new : AngularGeometry P'} {sign : Bool}
    {u : ℝ} (h : SamePhasesAt old new sign u) (angles : ∀ j, new.epsilon j ≤ old.epsilon j)
    (sides : ∀ j : Fin m, (new.room sign j).lower u < (old.room sign j).side u → j.val + 1 < m →
      (new.room sign j).side u ≤ (old.room sign j).side u) (j : Fin m) (kept : new.epsilon j = old.epsilon j) :
    (new.room sign j).good u = (old.room sign j).good u := by
  have oldBegan (i : Fin m) : (old.room sign i).start < u := (old.common_start sign i).trans_lt h.old_start
  have newBegan (i : Fin m) : (new.room sign i).start < u := (new.common_start sign i).trans_lt h.new_start
  have loop (q : ℕ) : ∀ i : Fin m, i.val = q → i.val + 1 < m → (new.room sign i).side u ≤ (old.room sign i).side u := by
    induction q with
    | zero =>
      intro i root next
      refine sides i ?_ next
      have low := (new.root_ray i root sign u (newBegan i)).2.1
      have zero : signedHeight sign (u : ℂ) = 0 := by cases sign <;> simp [signedHeight, lateralSign]
      rw [zero, Complex.ofReal_re] at low
      have collar := (old.room sign i).collar_small u (oldBegan i)
      have width := (old.room sign i).collar_positive u (oldBegan i)
      have order := (old.room sign i).ordered u (oldBegan i)
      linarith [ec_good_lt_side (old.room sign i) (oldBegan i)]
    | succ q ih =>
      intro i eq next
      refine sides i ?_ next
      let prev : Fin m := ⟨i.val - 1, by omega⟩
      have before := ih prev (by simp only [prev]; omega) (by simp only [prev]; omega)
      rw [new.entering_boundary sign i (by omega) u h.new_start]
      have width := (new.room sign prev).collar_positive u (newBegan prev)
      have below := ec_good_lt_side (new.room sign prev) (newBegan prev)
      have nested := old.contours_nested sign prev (by simp only [prev]; omega) u h.old_start
      have same : (⟨prev.val + 1, by simp only [prev]; omega⟩ : Fin m) = i := Fin.ext (by simp only [prev]; omega)
      rw [same] at nested
      have wide := (old.room sign prev).side_positive u (oldBegan prev)
      have collar := (old.room sign i).collar_positive u (oldBegan i)
      have last := ec_good_lt_side (old.room sign i) (oldBegan i)
      change (new.room sign prev).good u - (new.room sign prev).collarWidth u < _
      linarith
  refine h.good_eq angles kept fun i next => ?_
  exact (ec_good_lt_side (new.room sign i) (newBegan i)).le.trans (loop i.val i rfl (by have := j.isLt; omega))

set_option maxHeartbeats 2000000 in
/-- After one common delay the joins which keep their angles keep their good contours.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:91–112,142–147,191–205,1080–1115`. -/
theorem LaterTests.exists_contours {joins : Finset (Fin m)} {delay : ℝ} {old : ControlledPacketTests F b R ℕ}
    {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (same : SameFrame C Out)
    (L : LaterTests ∅ old mark A seed delay) (angular : A.InAngularRooms) (forward : old.UniformClockFreeThresholds)
    (sideMargin : ∀ i, (old.test i).geometry.sideWeight + 1 ≤ (A.test i).geometry.sideWeight)
    (power : ∀ i, (A.test i).geometry.sidePower ≤ (old.test i).geometry.sidePower)
    (width : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      2 * ((A.test i).geometry.room sign j).sideWidth u ≤ ((old.test i).geometry.room sign j).sideWidth u)
    (angles : ∀ i j, (A.test i).geometry.epsilon j ≤ (old.test i).geometry.epsilon j)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j = (old.test i).geometry.epsilon j) :
    ∃ (B : ControlledPacketTests F b W ℕ) (seed' : ∀ i, PacketFlagEvaluation C (B.test i)) (d : ℝ), 0 ≤ d ∧
      LaterTests joins old mark B seed' (delay + d) ∧ B.InAngularRooms ∧ RoomComparisonReadback A B ∧
      ∀ i, SamePacketPath (A.test i) (B.test i) ∧ (seed' i).lift = (seed i).lift ∧
        PacketTestStartRestriction (A.test i) (B.test i) ((A.test i).geometry.commonStart + d) ((A.test i).workingAnchor + d) := by
  obtain ⟨H, numerical, comparisons⟩ := earlierSideComparison_threshold old
  obtain ⟨wait, waitPositive, ready⟩ :=
    ControlledPacketTests.UniformClockFreeThresholds.exists_common_delay forward H (fun e used => (numerical e used).clockFree)
      fun e used => (numerical e used).mem_threshold old
  obtain ⟨uOld, smallOld⟩ := eventually_atTop.mp
    (old.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨uNew, smallNew⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  let d := max wait (max uOld uNew + old.anchorFloor + R.backstep)
  have dPositive : 0 ≤ d := waitPositive.trans (le_max_left _ _)
  have contours (i : ℕ) (sign : Bool) (j : Fin m) (hj : j ∈ joins) (u : ℝ) (late : (A.test i).geometry.commonStart + d < u) :
      ((A.test i).geometry.room sign j).good u = ((old.test i).geometry.room sign j).good u := by
    let T := old.test i
    let U := A.test i
    have past : U.geometry.commonStart < u := (le_add_of_nonneg_right dPositive).trans_lt late
    have oldPast : T.geometry.commonStart < u := (L.starts i).trans_lt past
    have after : T.geometry.commonStart + d ≤ u := (add_le_add_left (L.starts i) d).trans late.le
    have numericalReady : H.Ready T.path u := by
      apply ready i u
      change T.workingAnchor - R.backstep + wait ≤ u
      rw [← T.geometry_backstep]
      linarith only [after, le_max_left wait (max uOld uNew + old.anchorFloor + R.backstep)]
    have afterFloor : max uOld uNew ≤ u := by
      have anchor := (old.anchor_floor i).trans T.working_anchor_after_tuning
      rw [T.geometry_backstep] at after
      dsimp [d] at after
      linarith only [anchor, after, le_max_right wait (max uOld uNew + old.anchorFloor + R.backstep)]
    have oldErr : T.geometry.error.value u ≤ 1 / 100 :=
      (old.geometry_error_bound i u (T.geometry_backstep ▸ oldPast.le)).trans
        (smallOld u ((le_max_left _ _).trans afterFloor)).le
    have newErr : U.geometry.error.value u < 1 :=
      (A.geometry_error_bound i u (U.geometry_backstep ▸ past.le)).trans_lt (smallNew u ((le_max_right _ _).trans afterFloor))
    obtain ⟨log, cosine, scales, paid⟩ := comparisons i sign u oldPast numericalReady
    have sides := L.sides same i sign u past (sideMargin i) (power i) oldErr (by linarith only [oldErr, newErr]) log cosine
      scales (fun l => width i sign l u past) paid
    have phases : SamePhasesAt T.geometry U.geometry sign u := {
      old_start := oldPast
      new_start := past
      old_error := oldErr.trans_lt (by norm_num)
      new_error := newErr
      rate := fun l => congrFun (congrFun (L.rate i) l) u
      phase := fun l v there here => by
        unfold ecPhase
        rw [L.logarithm same i sign l l here there] }
    exact phases.good_of_sides (angles i) (fun l low next => (sides l low).2 next) j (held i j hj)
  obtain ⟨B, flags, LB, rooms, readB, cuts⟩ := L.cut angular d dPositive
  refine ⟨B, flags, d, dPositive, ⟨LB.path, LB.starts, LB.anchors, LB.lifts, fun i j hj => ?_, fun i sign j hj u past => ?_⟩,
    rooms, readB, cuts⟩
  · exact (congrFun (cuts i).2.2.epsilon j).trans (held i j hj)
  · exact (congrFun ((cuts i).2.2.rooms sign j).2.1 u).trans (contours i sign j hj u ((cuts i).2.2.start.symm.trans_lt past))

#print axioms SamePhasesAt.good_of_sides
#print axioms LaterTests.exists_contours

end Hilbert16.CleanRoom.JointGrowth
