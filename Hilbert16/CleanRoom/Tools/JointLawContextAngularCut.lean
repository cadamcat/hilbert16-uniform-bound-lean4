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
import Hilbert16.CleanRoom.Tools.JointLawSourceRoomReadback
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.RequestRooms.AngularRooms
/-! # Buffered angular rooms of a selected context family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
open private alignedInputEvaluation_lift alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The buffered cut of each selected room uses its original angles and side
parameter. One controlled family keeps the original inputs, lifts and goods.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–172;
04-calculus.tex:34–77. -/
theorem contextTests_cutAngularRooms_at_member_parameters_with_ordinary (A : ControlledPacketTests F b R ι)
    (flags : ∀ i, PacketFlagEvaluation C (A.test i)) :
    ∃ B : ControlledPacketTests F b R ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      (∀ i, (B.test i).InAngularRoomsAt ⟨(A.test i).geometry.sideWeight, (A.test i).geometry.epsilon⟩) ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        (E i).lift = (flags i).lift ∧
        (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      FlagSourceRoomRestriction flags E ∧
      (∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N)) ∧
      (∀ i sign j l z, ((B.test i).geometry.determination sign j).background z l =
        ((A.test i).geometry.determination sign j).background z l) ∧
      (∀ i sign j l z, ((B.test i).geometry.determination sign j).logarithm l z =
        ((A.test i).geometry.determination sign j).logarithm l z) ∧
      ∀ i, (B.test i).ordinary = (A.test i).ordinary := by
  choose G start det side' power epsilon constant error order logPower buffer rooms width root keptSide defining using
    fun i => AngularGeometry.exists_chartCut_with_source_controls (A.test i).geometry
  have inside (i : ι) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := (rooms i sign j).2
  obtain ⟨B, tests, comparisons, _, taylor⟩ := ControlledPacketTests.onSubgeometry A G
    (fun i => (start i).ge) inside det side' epsilon order error logPower A.commonBound
    (fun i => (constant i).trans_le ((A.geometry_bound i).trans (le_max_left _ _)))
    (max A.bufferBound 6)
    (fun i => (buffer i).trans_le (max_le_max (A.buffer_bound i) le_rfl))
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
      (fun sign j => (read i (fun D => (D.room sign j).domain)).symm ▸ inside i sign j)
      (fun sign j l z => by
        rw [read i (fun D => (D.determination sign j).background z l), det i])
      (fun sign j l z => by
        rw [read i (fun D => (D.determination sign j).logarithm l z), det i])
  have anchors (i : ι) : (B.test i).workingAnchor = (A.test i).workingAnchor := by
    rw [(tests i).2.2.2, start i, (A.test i).geometry_backstep]
    ring
  refine ⟨B, E, ?_, ?_, ?_, taylor, ?_, ?_, fun i => (tests i).2.1⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      exact (read i (fun D => D.epsilon j)).trans (congrFun (epsilon i) j)
    · exact (read i (fun D => D.sideWeight)).trans (side' i)
    · intro sign j u past
      rw [read i (fun D => (D.room sign j).start), (G i).common_start] at past
      rw [read i (fun D => (D.room sign j).upper u), read i (fun D => (D.room sign j).side u),
        read i (fun D => (D.room sign j).sideWidth u), read i (fun D => D.constant),
        read i (fun D => D.bufferPower), (tests i).1]
      exact width i sign j u past
    · rw [read i (fun D => D.sidePower), read i (fun D => D.bufferPower), power i, buffer i]
      have six : (6 : ℕ) ≤ max (A.test i).geometry.bufferPower 6 := le_max_right _ _
      have cast : (6 : ℝ) ≤ (max (A.test i).geometry.bufferPower 6 : ℕ) := by exact_mod_cast six
      linarith [(A.test i).geometry.sidePower_upper]
    · intro sign j first u past
      rw [read i (fun D => (D.room sign j).start), (G i).common_start] at past
      rw [read i (fun D => (D.room sign j).lower u), (tests i).1]
      exact root i sign j first u past
  · intro i
    exact ⟨same i, anchors i, (read i (fun D => D.commonStart)).trans (start i), rfl,
      (read i (fun D => D.epsilon)).trans (epsilon i), fun sign j =>
        (read i (fun D => (D.room sign j).good)).trans (rooms i sign j).1⟩

  · refine ⟨same, fun i => (tests i).1, anchors, comparisons,
      fun i sign j => (read i (fun D => (D.room sign j).domain)).symm ▸ inside i sign j,
      fun i => (read i (fun D => D.sideWeight)).trans (side' i),
      fun i => (read i (fun D => D.sidePower)).trans (power i),
      fun i j => (read i (fun D => D.epsilon j)).trans (congrFun (epsilon i) j),
      fun i sign j => (read i (fun D => (D.room sign j).good)).trans (rooms i sign j).1,
      fun i sign j => (read i (fun D => (D.room sign j).side)).trans (keptSide i sign j),
      fun i => (read i (fun D => D.sideDefining)).trans (defining i), ?_, ?_,
      fun _ _ => le_rfl, ?_, ?_, fun _ => rfl⟩
    · intro i sign j z
      rw [read i (fun D => (D.determination sign j).logarithm j z), det i]
    · intro i sign j z
      rw [read i (fun D => (D.determination sign j).scale j z), det i]
    · intro i c word
      simp only [E, Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms,
        Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubroomsWithValues, alignedInputEvaluation_jet]
    · intro i c
      simp only [E, Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms,
        Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubroomsWithValues, alignedInputEvaluation_lift]
  · intro i sign j l z
    rw [read i (fun D => (D.determination sign j).background z l), det i]
  · intro i sign j l z
    rw [read i (fun D => (D.determination sign j).logarithm l z), det i]

theorem contextTests_cutAngularRooms_at_member_parameters (A : ControlledPacketTests F b R ι)
    (flags : ∀ i, PacketFlagEvaluation C (A.test i)) :
    ∃ B : ControlledPacketTests F b R ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      (∀ i, (B.test i).InAngularRoomsAt ⟨(A.test i).geometry.sideWeight, (A.test i).geometry.epsilon⟩) ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        (E i).lift = (flags i).lift ∧
        (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      FlagSourceRoomRestriction flags E ∧
      (∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N)) ∧
      (∀ i sign j l z, ((B.test i).geometry.determination sign j).background z l =
        ((A.test i).geometry.determination sign j).background z l) ∧
      ∀ i sign j l z, ((B.test i).geometry.determination sign j).logarithm l z =
        ((A.test i).geometry.determination sign j).logarithm l z := by
  obtain ⟨B, E, inRoom, paths, readback, taylor, background, log, _⟩ :=
    contextTests_cutAngularRooms_at_member_parameters_with_ordinary A flags
  exact ⟨B, E, inRoom, paths, readback, taylor, background, log⟩

#print axioms contextTests_cutAngularRooms_at_member_parameters_with_ordinary
#print axioms contextTests_cutAngularRooms_at_member_parameters
end Hilbert16.CleanRoom.JointGrowth
