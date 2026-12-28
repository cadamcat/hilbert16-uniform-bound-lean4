import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Calculus.SideRoomsAtLargerConstant
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # A selected context family at a larger room constant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Raise the old context's numerical room constant uniformly across the
selected tests, preserving their common angles, good contours and local
Taylor controls. The narrower outward side widths pay the new bound.
Source: 02-flags.tex:581–630; 03-separation.tex:106–112,142–172. -/
theorem contextTests_raiseRoomConstant_with_readback (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (flags : ∀ i, PacketFlagEvaluation C (A.test i)) (M : ℝ)
    (larger : ∀ i, (A.test i).geometry.constant ≤ M) :
    ∃ B : ControlledPacketTests F b R ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      B.InAngularRooms ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        (B.test i).geometry.constant = M ∧ (E i).lift = (flags i).lift ∧
        (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      RoomComparisonReadback A B ∧
      (∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N)) := by
  choose G select using fun i => AngularGeometry.enlargeConstant_with_side_rooms (A.test i).geometry M (larger i)
  have keep (i : ι) := select i
  choose constant start det side power epsilon error order logPower buffer rooms charts using keep
  obtain ⟨B, tests, threshold, _, taylor⟩ := ControlledPacketTests.onSubgeometry A G
    (fun i => (start i).ge) rooms det side epsilon order error logPower M
    (fun i => (constant i).trans_le (le_max_right _ _)) A.bufferBound
    (fun i => (buffer i).trans_le (A.buffer_bound i))
  have read (i : ι) {U : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → U) :
      f (B.test i).geometry = f (G i) :=
    geometry_value (tests i).1 (tests i).2.2.1 f
  have same (i : ι) : SamePacketPath (A.test i) (B.test i) := by
    unfold SamePacketPath
    rw [(tests i).1, (tests i).2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let E (i : ι) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags i)
      (funext fun z => PacketTest.SameInputs.input_eq (same i) z)
      (fun sign j => (read i (fun D => (D.room sign j).domain)).symm ▸ rooms i sign j)
      (fun sign j l z => by
        rw [read i (fun D => (D.determination sign j).background z l), det i])
      (fun sign j l z => by
        rw [read i (fun D => (D.determination sign j).logarithm l z), det i])
  have anchors (i : ι) : (B.test i).workingAnchor = (A.test i).workingAnchor := by
    rw [(tests i).2.2.2, start i, (A.test i).geometry_backstep]
    ring
  refine ⟨B, E, ?_, ?_, ?_, taylor⟩
  · obtain ⟨angles, paid, inside⟩ := angular
    refine ⟨angles, paid, fun i => ?_⟩
    obtain ⟨oldAngle, oldSide, oldUpper, oldBuffer, oldRoot⟩ := inside i
    refine ⟨fun j => (read i (fun D => D.epsilon j)).trans ((congrFun (epsilon i) j).trans (oldAngle j)),
      (read i (fun D => D.sideWeight)).trans ((side i).trans oldSide), ?_, ?_, ?_⟩
    · intro sign j u past
      rw [read i (fun D => (D.room sign j).start), (G i).common_start, start i,
        ← (A.test i).geometry.common_start sign j] at past
      let T := (A.test i).geometry.room sign j
      obtain ⟨upper, width⟩ := oldUpper sign j u past
      obtain ⟨_, _, sideRoom, _, widthRoom, upperRoom⟩ := charts i sign j
      have c : 0 < (A.test i).geometry.constant := (A.test i).geometry.constant_positive
      have Mpos : 0 < M := c.trans_le (larger i)
      have ratio := div_pos c Mpos
      have rate := (A.test i).geometry.rates_positive sign j u past
      have log := (A.test i).geometry.reference_positive sign j j u past
      have base : 0 < 1 + (A.test i).path.referenceLog j u := by linarith
      rw [read i (fun D => (D.room sign j).upper u), read i (fun D => (D.room sign j).side u),
        read i (fun D => (D.room sign j).sideWidth u), read i (fun D => D.constant),
        read i (fun D => D.bufferPower), upperRoom u, widthRoom u, sideRoom,
        constant i, buffer i, (tests i).1]
      constructor
      · have scaled := mul_le_mul_of_nonneg_left (show T.upper u - T.side u ≤ 2 * T.sideWidth u by
            exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using upper)) ratio.le
        change T.side u + (A.test i).geometry.constant / M * (T.upper u - T.side u) ≤
          T.side u + 2 * ((A.test i).geometry.constant / M * T.sideWidth u)
        nlinarith only [scaled]
      · refine (mul_le_mul_of_nonneg_left width ratio.le).trans_eq ?_
        field_simp [ne_of_gt c, ne_of_gt Mpos, ne_of_gt rate, ne_of_gt base]
    · rwa [read i (fun D => D.sidePower), read i (fun D => D.bufferPower), power i, buffer i]
    · intro sign j root u past
      rw [read i (fun D => (D.room sign j).start), (G i).common_start, start i,
        ← (A.test i).geometry.common_start sign j] at past
      rw [read i (fun D => (D.room sign j).lower u), (charts i sign j).1, (tests i).1]
      exact oldRoot sign j root u past
  · intro i
    exact ⟨same i, anchors i, (read i (fun D => D.commonStart)).trans (start i),
      (read i (fun D => D.constant)).trans (constant i), rfl,
      (read i (fun D => D.epsilon)).trans (epsilon i), fun sign j =>
        (read i (fun D => (D.room sign j).good)).trans (charts i sign j).2.1⟩
  · refine ⟨threshold, fun i sign j => (read i (fun D => (D.room sign j).domain)).symm ▸ rooms i sign j, ?_,
      fun i => ((read i (fun D => D.sidePower)).trans (power i)).le⟩
    intro i sign j z _
    rw [read i (fun D => (D.determination sign j).logarithm j z), det i]

#print axioms contextTests_raiseRoomConstant_with_readback

end Hilbert16.CleanRoom.JointGrowth
