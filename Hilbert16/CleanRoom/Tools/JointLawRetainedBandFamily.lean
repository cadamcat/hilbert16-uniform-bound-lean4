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
import Hilbert16.CleanRoom.Tools.JointLawRetainedBandBoundaries
import Hilbert16.CleanRoom.Tools.JointLawRetainedFamilyRooms
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # A controlled family fitted inside the earlier bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

/-- Fit each actual later band to the earlier one at the paid lower
and upper boundary comparisons. All working anchors, comparison
expressions, band lifts, contours and Taylor controls are retained.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147,191–205;
04-calculus.tex:34–77,95–109. -/
theorem contextTests_insideOlderBands
    (old : ControlledPacketTests F b R ι) (A : ControlledPacketTests F b W ι)
    (angular : A.InAngularRooms) (flags : ∀ i, PacketFlagEvaluation C (A.test i))
    (starts : ∀ i, (old.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (enter : ∀ i sign (j : Fin m) u, 0 < j.val → (A.test i).geometry.commonStart < u →
      ((old.test i).geometry.room sign j).lower u ≤ ((A.test i).geometry.room sign j).lower u)
    (clear : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).side u + ((A.test i).geometry.room sign j).sideWidth u <
        ((old.test i).geometry.room sign j).upper u) :
    ∃ B : ControlledPacketTests F b W ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      B.InAngularRooms ∧ RoomComparisonReadback A B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain) ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        (E i).lift = (flags i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      (∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N)) ∧
      ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower ∧ (B.test i).path = (A.test i).path ∧
        (B.test i).ordinary = (A.test i).ordinary := by
  choose G start det side power epsilon constant error order logPower buffer rooms using fun i =>
    (A.test i).geometry.exists_rooms_inside_older (old.test i).geometry (starts i) (enter i) (clear i)
  obtain ⟨B, tests, threshold, _, taylor⟩ := Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry A G
    (fun i => (start i).ge) (fun i sign j => (rooms i sign j).1) det side epsilon order error logPower A.commonBound
    (fun i => (constant i).trans_le ((A.geometry_bound i).trans (le_max_left _ _)))
    A.bufferBound (fun i => (buffer i).trans_le (A.buffer_bound i))
  have read (i : ι) {U : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → U) :
      f (B.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have same (i : ι) : SamePacketPath (A.test i) (B.test i) := by
    unfold SamePacketPath
    rw [(tests i).1, (tests i).2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have domains (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ (rooms i sign j).1
  let E (i : ι) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags i)
      (funext (PacketTest.SameInputs.input_eq (same i))) (domains i)
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).background z l), det i])
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).logarithm l z), det i])
  have readback : RoomComparisonReadback A B := ⟨threshold, domains, fun i sign j z _ => by
    rw [read i (fun g => (g.determination sign j).logarithm j z), det i],
    fun i => ((read i (fun g => g.sidePower)).trans (power i)).le⟩
  have older (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ (rooms i sign j).2.1
  have sameStart (i : ι) : (B.test i).geometry.commonStart = (A.test i).geometry.commonStart :=
    (read i (fun g => g.commonStart)).trans (start i)
  have anchor (i : ι) : (B.test i).workingAnchor = (A.test i).workingAnchor := by
    rw [(tests i).2.2.2, start i, (A.test i).geometry_backstep]
    ring
  refine ⟨B, E, ?_, readback, older, fun i => ⟨same i, anchor i, sameStart i, rfl,
    (read i (fun g => g.epsilon)).trans (epsilon i),
    fun sign j => (read i (fun g => (g.room sign j).good)).trans (rooms i sign j).2.2.1⟩, taylor,
    fun i => ⟨(read i (fun g => g.sidePower)).trans (power i), (tests i).1, (tests i).2.1⟩⟩
  obtain ⟨p, weight, h⟩ := angular
  refine ⟨p, weight, fun i => ?_⟩
  have original := h i
  refine ⟨fun j => (read i (fun g => g.epsilon j)).trans ((congrFun (epsilon i) j).trans (original.1 j)),
    (read i (fun g => g.sideWeight)).trans ((side i).trans original.2.1), ?_, ?_, ?_⟩
  · intro sign j u after
    rw [(B.test i).geometry.common_start sign j, sameStart i, ← (A.test i).geometry.common_start sign j] at after
    obtain ⟨upper, width⟩ := original.2.2.1 sign j u after
    rw [read i (fun g => (g.room sign j).side u), read i (fun g => (g.room sign j).sideWidth u),
      read i (fun g => (g.room sign j).upper u), read i (fun g => g.constant), read i (fun g => g.bufferPower),
      (rooms i sign j).2.2.2.1, (rooms i sign j).2.2.2.2.1, constant i, buffer i, (tests i).1]
    exact ⟨((rooms i sign j).2.2.2.2.2.2.2 u).trans upper, width⟩
  · rw [read i (fun g => g.sidePower), read i (fun g => g.bufferPower), power i, buffer i]
    exact original.2.2.2.1
  · intro sign j root u after
    rw [(B.test i).geometry.common_start sign j, sameStart i, ← (A.test i).geometry.common_start sign j] at after
    rw [read i (fun g => (g.room sign j).lower u), (tests i).1]
    exact (original.2.2.2.2 sign j root u after).trans ((rooms i sign j).2.2.2.2.2.2.1 u)

#print axioms contextTests_insideOlderBands

end Hilbert16.CleanRoom.JointGrowth
