import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Reanchoring the prepared context on the same path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint
open private alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem restrictedDeterminationValue {P Q : FreePath F}
    {E : Bool → Fin m → BandDetermination P} {V : Bool → Fin m → BandDetermination Q}
    (path : P = Q) (same : HEq E V)
    (value : ∀ {P : FreePath F}, (Bool → Fin m → BandDetermination P) → ℂ) :
    value E = value V := by
  subst Q
  rw [eq_of_heq same]

/-- A prescribed later cut preserves the angles and ordinary Taylor
control of the given tests. Source: `03-separation.tex:91–112,142–147`;
`04-calculus.tex:42–77,95–127`. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketStartRestriction.angularTaylor
    {N : ℕ} {A : ControlledPacketTests F b R ι} {a : ι → ℝ}
    (B : ControlledPacketStartRestriction A (fun i => a i - R.backstep) a)
    (angular : A.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl A N))
    (later : ∀ i, (A.test i).workingAnchor ≤ a i) :
    B.family.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B.family N) := by
  let new := B.family
  have move (i : ι) : (A.test i).geometry.commonStart ≤ a i - R.backstep := by
    rw [(A.test i).geometry_backstep]
    exact sub_le_sub_right (later i) _
  obtain ⟨room, sideWeight, inside⟩ := angular
  obtain ⟨H⟩ := taylor
  have forward (i : ι) : (A.test i).workingAnchor - R.backstep ≤ (new.test i).workingAnchor - R.backstep := by
    rw [(B.tests i).anchor]
    exact sub_le_sub_right (later i) _
  have start (i : ι) (sign : Bool) (j : Fin m) :
      ((A.test i).geometry.room sign j).start ≤ ((new.test i).geometry.room sign j).start := by
    rw [(A.test i).geometry.common_start, (new.test i).geometry.common_start, (B.tests i).start]
    exact move i
  have restrict (i : ι) (sign : Bool) (j : Fin m) :
      ((new.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := by
    rw [(B.tests i).domains sign j]
    exact Set.inter_subset_left
  refine ⟨⟨room, sideWeight, ?_⟩, ?_⟩
  · intro i
    obtain ⟨eps, side, upper, buffer, first⟩ := inside i
    let h := B.tests i
    refine ⟨fun j => (congrFun h.epsilon j).trans (eps j), h.sideWeight.trans side, ?_, ?_, ?_⟩
    · intro sign j u past
      rw [(h.rooms sign j).2.2.2.1, (h.rooms sign j).2.2.1, (h.rooms sign j).2.2.2.2.2,
        h.constant, h.bufferPower, congrArg (fun P : FreePath F => P.rate j u) h.path,
        congrArg (fun P : FreePath F => P.referenceLog j u) h.path]
      exact upper sign j u ((start i sign j).trans_lt past)
    · rw [h.sidePower, h.bufferPower]
      exact buffer
    · intro sign j root u past
      rw [(h.rooms sign j).1, congrArg (fun P : FreePath F => P.rate j u) h.path]
      exact first sign j root u ((start i sign j).trans_lt past)
  · refine ⟨⟨H.constant, H.constant_positive, H.smallJets, ?_, ?_, ?_⟩⟩
    · intro i j r order u hz past
      rw [(B.tests i).ordinary] at hz ⊢
      exact H.real_jet_bound i j r order u hz ((forward i).trans past)
    · intro L i j r positive order u hz past near
      rw [(B.tests i).ordinary] at hz ⊢
      rw [(B.tests i).path] at near
      exact H.positive_jet_small L i j r positive order u hz ((forward i).trans past) near
    · intro i sign j l u v hz past
      rw [(B.tests i).ordinary]
      exact H.comparison i sign j l u v (restrict i sign j hz) ((forward i).trans past)

/-- Move a prepared context's working anchors farther along the same
paths. Its angular parameters, ordinary Taylor controls and cutoff
determinations are kept on the resulting rooms.
Source: 03-separation.tex:91–112,146–147,191–204; 04-calculus.tex:34–77,95–127. -/
theorem contextTests_reanchor_with_cutoffs {N : ℕ} (A : ControlledPacketTests F b R ι)
    (angular : A.InAngularRooms) (flags : ∀ i, PacketFlagEvaluation C (A.test i))
    (taylor : Nonempty (OrdinaryTaylorControl A N))
    (a : ι → ℝ) (later : ∀ i, (A.test i).workingAnchor ≤ a i) :
    ∃ B : ControlledPacketStartRestriction A (fun i => a i - R.backstep) a,
      ∃ seeds : ∀ i, PacketFlagEvaluation C (B.family.test i),
        B.family.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B.family N) ∧
        RoomComparisonReadback A B.family ∧ ∀ i, ((seeds i).lift = (flags i).lift ∧
          SamePacketPath (A.test i) (B.family.test i)) ∧
          (∀ c, (seeds i).cutoffDomain c = (flags i).cutoffDomain c) ∧
          ∀ c word, ((seeds i).cutoff c).jet word = ((flags i).cutoff c).jet word := by
  have move (i : ι) : (A.test i).geometry.commonStart ≤ a i - R.backstep := by
    rw [(A.test i).geometry_backstep]
    exact sub_le_sub_right (later i) _
  obtain ⟨B⟩ := controlledPacket_startRestriction_exists A _ a move later (fun _ => rfl)
  let new := B.family
  let seeds (i : ι) : PacketFlagEvaluation C (new.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags i) (B.tests i).input.symm
      (fun sign j z hz => by rw [(B.tests i).domains sign j] at hz; exact hz.1)
      (fun sign j l z => restrictedDeterminationValue (B.tests i).path.symm
        (B.tests i).determination.symm (fun E => (E sign j).background z l))
      (fun sign j l z => restrictedDeterminationValue (B.tests i).path.symm
        (B.tests i).determination.symm (fun E => (E sign j).logarithm l z))
  obtain ⟨angularB, taylorB⟩ := B.angularTaylor angular taylor later
  have restrict (i : ι) (sign : Bool) (j : Fin m) :
      ((new.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := by
    rw [(B.tests i).domains sign j]
    exact Set.inter_subset_left
  have readback : RoomComparisonReadback A new := by
    refine ⟨B.threshold, restrict, fun i sign j z _ => ?_, fun i => (B.tests i).sidePower.le⟩
    exact restrictedDeterminationValue (B.tests i).path (B.tests i).determination
      (fun E => (E sign j).logarithm j z)
  refine ⟨B, seeds, angularB, taylorB, readback, ?_⟩
  · intro i
    let h := B.tests i
    refine ⟨⟨rfl, ?_⟩, fun _ => rfl, fun c word =>
      congrFun (alignedInputEvaluation_jet (B.tests i).input.symm ((flags i).cutoff c) Set.Subset.rfl) word⟩
    unfold SamePacketPath
    rw [h.path, h.ordinary]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Move a prepared context's working anchors farther along the same
paths. Its angular parameters, ordinary Taylor controls and cutoff
determinations are kept on the resulting rooms.
Source: 03-separation.tex:91–112,146–147,191–204; 04-calculus.tex:34–77,95–127. -/
theorem contextTests_reanchor_at_order {N : ℕ} (A : ControlledPacketTests F b R ι)
    (angular : A.InAngularRooms) (flags : ∀ i, PacketFlagEvaluation C (A.test i))
    (taylor : Nonempty (OrdinaryTaylorControl A N))
    (a : ι → ℝ) (later : ∀ i, (A.test i).workingAnchor ≤ a i) :
    ∃ B : ControlledPacketStartRestriction A (fun i => a i - R.backstep) a,
      ∃ seeds : ∀ i, PacketFlagEvaluation C (B.family.test i),
        B.family.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B.family N) ∧
        RoomComparisonReadback A B.family ∧ ∀ i, (seeds i).lift = (flags i).lift ∧
          SamePacketPath (A.test i) (B.family.test i) := by
  obtain ⟨B, seeds, angularB, taylorB, read, same⟩ := contextTests_reanchor_with_cutoffs A angular flags taylor a later
  exact ⟨B, seeds, angularB, taylorB, read, fun i => (same i).1⟩

#print axioms ControlledPacketStartRestriction.angularTaylor
#print axioms contextTests_reanchor_with_cutoffs
#print axioms contextTests_reanchor_at_order
end Hilbert16.CleanRoom.JointGrowth
